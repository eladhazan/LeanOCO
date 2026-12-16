// Book.md is the single source of chapter titles, item numbers and Lean links.
function parseCatalog(markdown) {
  const chapters = [];
  let chapter;
  for (const raw of markdown.split("\n")) {
    const line = raw.trim();
    const heading = line.match(/^## Chapter (\d+)$/);
    if (heading) {
      chapter = { number: Number(heading[1]), title: "", notes: "", items: [] };
      chapters.push(chapter);
      continue;
    }
    if (!chapter) continue;

    const notes = line.match(/^\[([^\]]+)\]\((Chapter\d+\.md)\)/);
    if (notes) {
      chapter.title = notes[1];
      chapter.notes = notes[2];
      continue;
    }
    if (!line.startsWith("|") || /^\|\s*(Book item|:?-)/.test(line)) continue;

    const row = line.match(/^\|\s*([^|]+?)\s*\|\s*([^|]+?)\s*\|\s*(.*?)\s*\|?$/);
    if (!row) throw new Error("Unexpected table row in chapter " + chapter.number);
    const [, label, declarations, coverage] = row;
    // Some descriptions link to additional proofs or counterexamples.
    const links = /\[([^\]]+)\]\((\.\.\/LeanOCO\/[\w/.-]+\.lean(?:#L\d+(?:-L\d+)?)?)\)/g;
    const proofs = Array.from((declarations + " " + coverage).matchAll(links),
      ([, name, path]) => ({ name: name.replace(/`/g, ""), path }));
    if (!proofs.length) throw new Error("Missing Lean link for " + label);
    const description = coverage.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1").replace(/`/g, "");
    chapter.items.push({ label, proofs, description });
  }
  if (!chapters.length || chapters.some(c => !c.notes || !c.items.length)) {
    throw new Error("Incomplete chapter index in Book.md");
  }
  return chapters;
}
