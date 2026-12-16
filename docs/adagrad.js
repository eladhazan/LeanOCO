// The sharp coefficient for both AdaGrad variants in §5.6.
(() => {
  const root = document.getElementById("adagrad");
  if (!root) return;
  const minimum = Math.SQRT1_2;
  const coefficient = rho => rho + 1 / (2 * rho);

  root.innerHTML = `
    <div class="values">
      <span><i>ρ</i> = <b></b></span>
      <output for="adagrad-rate"><i>C</i>(<i>ρ</i>) = <b></b></output>
    </div>
    <div class="plot">
      <svg role="img" aria-label="C of rho equals rho plus one over twice rho. It falls to a minimum of √2 at ρ = 1/√2, then rises to 1.5 at ρ = 1 and beyond."></svg>
      <input aria-label="Normalized learning rate ρ" id="adagrad-rate"
             type="range" min="0.25" max="1.75" value="0.707" step="0.001">
    </div>
    <div class="presets">
      <button type="button">Minimum <span>ρ = 1/√2</span></button>
      <button type="button">Unit rate <span>ρ = 1</span></button>
    </div>`;

  const svg = root.querySelector("svg");
  const rate = root.querySelector("input");
  const [rhoValue, boundValue] = root.querySelectorAll("b");
  const [optimal, book] = root.querySelectorAll("button");
  const y = c => 186 - (c - 1.3) * 164;
  const x = rho => 42 + (rho - 0.25) * (svg.clientWidth - 70) / 1.5;

  function update() {
    // Snap the nearest slider step to the exact optimum.
    const value = rate.valueAsNumber;
    const rho = Math.abs(value - minimum) < rate.step / 2 ? minimum : value;
    const bound = coefficient(rho);
    rhoValue.textContent = rho.toFixed(3);
    boundValue.textContent = bound.toFixed(3);
    optimal.setAttribute("aria-pressed", rho === minimum);
    book.setAttribute("aria-pressed", rho === 1);
    svg.querySelector(".cursor").setAttribute("transform", `translate(${x(rho)},${y(bound)})`);
    svg.querySelector(".guide").setAttribute("y2", y(1.3) - y(bound));
  }

  function draw() {
    const grid = [1.4, 1.6, 1.8, 2, 2.2].map(c => `
      <line x1="${x(.25)}" y1="${y(c)}" x2="${x(1.75)}" y2="${y(c)}" />
      <text x="31" y="${y(c) + 4}" text-anchor="end">${c.toFixed(1)}</text>`);
    const ticks = svg.clientWidth >= 380
      ? [.25, .5, minimum, 1, 1.25, 1.5, 1.75] : [.25, minimum, 1, 1.5, 1.75];
    const points = Array.from({ length: 301 }, (_, i) => {
      const rho = .25 + i / 200;
      return `${x(rho)},${y(coefficient(rho))}`;
    });
    svg.innerHTML = `
      ${grid.join("")}
      ${ticks.map(t => `<text x="${x(t)}" y="211" text-anchor="middle">${t === minimum ? "1/√2" : t}</text>`).join("")}
      <text class="axis" x="5" y="18">C(ρ)</text>
      <text class="axis" x="${x(1.75) + 14}" y="190">ρ</text>
      <polyline points="${points.join(" ")}" />
      ${[minimum, 1].map(t => `<circle cx="${x(t)}" cy="${y(coefficient(t))}" r="4"/>`).join("")}
      <g class="cursor"><line class="guide"/><circle r="6"/></g>`;
    update();
  }

  rate.addEventListener("input", update);
  optimal.onclick = () => { rate.value = minimum; update(); };
  book.onclick = () => { rate.value = 1; update(); };
  draw();
  new ResizeObserver(draw).observe(svg);
})();
