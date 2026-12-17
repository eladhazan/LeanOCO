(() => {
  const book = document.querySelector(".jacket img");
  function showFallback() { book.hidden = true; }
  book.addEventListener("error", showFallback);
  if (book.complete && !book.naturalWidth) showFallback();

  // Each highlight has a shareable URL. Without JS all four remain readable.
  const features = Array.from(document.querySelectorAll(".options a"));
  const featureBox = document.querySelector("#findings");
  function select(href) {
    for (const link of features) {
      const active = link.hash === href;
      if (active) link.setAttribute("aria-current", "true");
      else link.removeAttribute("aria-current");
      document.querySelector(link.hash).hidden = !active;
    }
  }
  for (const link of features) {
    link.addEventListener("click", event => {
      if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
      event.preventDefault();
      history.pushState(null, "", link.hash);
      select(link.hash);
      if (featureBox.getBoundingClientRect().top > 65) featureBox.scrollIntoView();
    });
  }
  const isFeature = () => features.some(link => link.hash === location.hash);
  select(isFeature() ? location.hash : features[0].hash);
  if (isFeature()) window.addEventListener("load", () => featureBox.scrollIntoView());
  window.addEventListener("hashchange", () => {
    if (isFeature()) {
      select(location.hash);
      featureBox.scrollIntoView();
    } else if (!location.hash || location.hash === "#findings") select(features[0].hash);
  });

  const base = "https://github.com/eladhazan/LeanOCO/blob/main/docs/";
  const index = document.getElementById("chapters");
  const search = document.getElementById("search");
  const status = document.getElementById("status");
  const clear = document.querySelector(".search button");
  const expand = document.getElementById("expand");
  const page = [30, 41, 64, 81, 94, 123, 148, 161, 173, 191, 207, 217, 229];

  function element(tag, text, className) {
    const node = document.createElement(tag);
    if (text) node.textContent = text;
    if (className) node.className = className;
    return node;
  }
  function link(text, path) {
    const a = element("a", text, "external");
    a.href = new URL(path, base);
    return a;
  }
  const count = n => n === 1 ? "1 entry" : n + " entries";
  const normalize = s => s.toLowerCase().replace(/[–—_-]/g, " ").replace(/\s+/g, " ").trim();
  // The book often uses a different name than the Lean declaration.
  const keywords = {
    "Theorem 5.6": "mirror descent bregman local norm omd",
    "Theorem 5.8": "follow the perturbed leader fpl ftpl",
    "Corollary 5.9": "follow the perturbed leader fpl ftpl",
    "Theorem 5.12": "adagrad adaptive gradient sharp coefficient",
    "Theorem 6.9": "flaxman kalai mcmahan",
    "Theorem 7.3": "frank wolfe online ocg ocg_regret",
    "Algorithm 27": "frank wolfe online ocg",
    "Theorem 9.4": "empirical risk minimization agnostic pac sample complexity",
    "Theorem 9.5": "online to batch conversion martingale regret",
    "Theorem 9.7": "azuma hoeffding inequality martingale concentration",
    "Theorem 9.9": "sample compression generalization bound",
    "Theorem 10.1": "path length moving comparator projected ogd",
    "Definition 10.2": "adaptive regret",
    "Theorem 10.3": "adaptive regret exp concave experts",
    "Theorem 10.5": "adaptive interval regret flh",
    "Theorem 10.6": "adaptive regret simple flh",
    "Theorem 10.7": "follow the leading history pruned histories dyadic pruning",
    "Proposition 10.8": "flh flh2 posterior weights log ratio",
    "Lemma 10.10": "flh2 pruned histories",
    "Definition 11.1": "weak learner weak learning realizable classification",
    "Theorem 11.2": "strict majority vote margin weak learner",
    "Algorithm 34": "oco eg exponential weights sample compression confidence amplification unweighted majority vote",
    "Algorithm 35": "ada boost weighted majority vote exponential reweighting",
    "Algorithm 36": "§12.2.1 single weak learner one call per round subgradient projection",
    "Theorem 12.2": "§12.2.1 single weak learner one call per round adaptive linear feedback subgradient projection",
    "§12.2.2": "two experts sampled hedge randomized fixed sequence feedback absolute loss",
    "Lemma 12.4": "ball smoothing error distance penalty projection",
    "Theorem 12.5": "smoothing radius randomized expected regret independent copies",
    "Algorithm 37": "frank wolfe independent copies weak online learners",
    "Algorithm 38": "oco to blackwell approachability",
    "Algorithm 39": "blackwell approachability to oco",
    "Lemma 14.1": "nonconvex maxcut max cut hardness hastad håstad rounding",
    "Definition 14.2": "nonconvex constrained stationarity gradient mapping",
    "Algorithm 40": "nonconvex offline gradient descent random iterate",
    "Theorem 14.3": "nonconvex smooth gradient descent stationarity",
    "Definition 14.4": "nonconvex time smoothing sliding window",
    "Proposition 14.5": "nonconvex stationarity random iterate",
    "Algorithm 41": "nonconvex time smoothed online gradient descent ogd",
    "Theorem 14.6": "nonconvex time smoothed ogd hazan singh zhang",
    "Lemma 14.7": "nonconvex projected gradient descent",
    "Lemma 14.8": "nonconvex time smoothed ogd",
    "Algorithm 42": "nonconvex follow the perturbed leader ftpl fpl",
    "Theorem 14.9": "nonconvex ftpl fpl gaussian oracle agarwal gonen hazan suggala netrapalli"
  };
  function makeChapter(chapter) {
    const group = element("details");
    group.id = "chapter-" + chapter.number;
    const heading = element("summary");
    const total = element("small", count(chapter.items.length));
    heading.append(element("span", String(chapter.number).padStart(2, "0")),
      element("strong", chapter.title), total);
    const refs = element("div", "", "chapterlinks");
    refs.append(link("Proof notes", chapter.notes));
    if (chapter.number === 5) refs.append(link("FPL", "FPL.md"), link("AdaGrad", "AdaGrad.md"));
    const pdf = page[chapter.number - 1];
    if (pdf) refs.append(link(chapter.number >= 12 ? "PDF (arXiv v3)" : "Book PDF", "https://arxiv.org/pdf/1909.05207v3#page=" + pdf));
    const list = element("ul", "", "chapteritems");
    const rows = chapter.items.map(item => {
      const row = element("li");
      const proofs = element("div");
      for (const proof of item.proofs) {
        const a = link("", proof.path);
        a.append(element("code", proof.name));
        proofs.append(a);
      }
      row.append(element("b", item.label), element("span", item.description), proofs);
      list.append(row);
      const terms = [chapter.title, "Chapter " + chapter.number, item.label, item.description,
        keywords[item.label], ...item.proofs.map(p => p.name + " " + p.path.split("/").pop().split(".")[0])];
      return { row, terms: normalize(terms.join(" ")) };
    });
    group.append(heading, refs, list);
    return { group, rows, total };
  }

  function mount(catalog) {
    const groups = catalog.map(makeChapter);
    const visible = () => groups.filter(g => !g.group.hidden);
    const allOpen = () => visible().every(g => g.group.open);
    function updateButton() {
      expand.textContent = allOpen() ? "Collapse all" : "Expand all";
    }
    function filter() {
      const query = normalize(search.value);
      const tokens = query.split(" ");
      let hits = 0;
      for (const { group, rows, total } of groups) {
        let n = 0;
        for (const { row, terms } of rows) {
          // Keep searches for a weighted vote distinct from an unweighted vote.
          row.hidden = !tokens.every(t => t === "weighted" ? /\bweighted\b/.test(terms) : terms.includes(t));
          if (!row.hidden) n++;
        }
        group.hidden = n === 0;
        group.open = !!query && n > 0;
        total.textContent = count(n);
        hits += n;
      }
      clear.hidden = !search.value;
      status.textContent = hits ? count(hits) : "No matches. Try “Hedge” or “7.3”.";
      expand.hidden = !hits;
      updateButton();
    }
    function openAnchor() {
      const choice = groups.find(g => "#" + g.group.id === location.hash);
      if (!choice) return;
      search.value = "";
      filter();
      choice.group.open = true;
      choice.group.scrollIntoView();
    }
    for (const g of groups) g.group.addEventListener("toggle", updateButton);
    search.addEventListener("input", filter);
    clear.onclick = () => { search.value = ""; filter(); search.focus(); };
    expand.onclick = () => {
      const open = !allOpen();
      for (const { group } of visible()) group.open = open;
      updateButton();
    };
    index.replaceChildren(...groups.map(g => g.group));
    document.querySelector(".search").hidden = false;
    document.querySelector(".meta").hidden = false;
    filter();
    window.addEventListener("hashchange", openAnchor);
    openAnchor();
    if (location.hash === "#verify") document.getElementById("verify").scrollIntoView();
  }
  // Load the index with the same revision as this script and revalidate on later visits.
  const revision = new URL(document.currentScript.src).search;
  fetch("Book.md" + revision, { cache: "no-cache" })
    .then(response => {
      if (!response.ok) throw new Error("Book index unavailable");
      return response.text();
    })
    .then(parseCatalog)
    .then(mount)
    .catch(error => console.warn("Using the GitHub index instead.", error));
})();
