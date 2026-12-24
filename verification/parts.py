"""Which part of the book each chapter file and each headline claim belongs to."""
import re
from pathlib import Path


def layout(src):
    """[(chapter file stem, part)] in the order of the complete book; part is "1".."9", "front" or "record"."""
    src = Path(src)
    out = []

    def walk(name, part):
        tex = re.sub(r"(?<!\\)%.*", "", (src / (name + ".tex")).read_text())
        for sub in re.findall(r"\\input\{((?:chapters|parts)/[^}]+?)(?:\.tex)?\}", tex):
            if sub.startswith("parts/"):
                stem = sub[6:]
                walk(sub, stem[1:] if re.fullmatch(r"p\d", stem) else stem)
            else:
                out.append((sub[9:], part))
                walk(sub, part) if "\\input{chapters/" in (src / (sub + ".tex")).read_text() else None

    walk("main", "front")
    return out


# Claims whose statements lie in more than one part, or in the record only: the part that answers
# the question of the claim. Everything else follows from the statements themselves.
HOME = {
    "FAMA-H051": "3",     # three Lean cores; the first supports jmc:thm:mono of Part 3
    "FAMA-H056": "3",     # three Lean cores; the first supports jbs:prop:path of Part 3
    "FAMA-H061": "1",     # two Lean cores; the first supports lv:thm:K of Part 1
    "FAMA-H087": "3",     # Lean cores about round trips and transition paths of Part 3
    "FAMA-H108": "1",     # the discrete information identity belongs with the learning law
}


def label_parts(src):
    """label -> part of the file that holds it."""
    out = {}
    for name, part in layout(src):
        tex = re.sub(r"(?<!\\)%.*", "", (Path(src) / "chapters" / (name + ".tex")).read_text())
        for lab in re.findall(r"\\label\{([^}]*)\}", tex):
            out[lab] = part
    return out


def part_of_headline(h, labels):
    """The part that holds the first label of the claim; HOME decides the listed exceptions."""
    if h["id"] in HOME:
        return HOME[h["id"]]
    for lab in h["labels"]:
        if labels.get(lab, "").isdigit():
            return labels[lab]
    raise SystemExit("no part for headline %s %s" % (h["id"], h["labels"]))
