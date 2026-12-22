"""Materialize starter translates in a chosen directory. Standard Python only."""
import json
import sys
from pathlib import Path


def generate(v, starter):
    n = v // 12
    m = 6*n

    def move(x, h):
        a, layer = divmod(x, 2)
        if n == 9:
            j, i = divmod(a, 18)
            k, l = divmod(h, 18)
            a = ((j+k) % 3)*18 + (i+l) % 18
        else:
            a = (a+h) % m
        return 2*a + layer

    def orbit(row, shifts):
        return [[move(x, h) for x in block] for h in shifts for block in row]

    pairs = [orbit([[0, 2*s+1]], range(m)) for s in starter["matchings"]]
    reps = [h for h in range(m) if h % 18 < 9] if n == 9 else range(m//2)
    fours = [orbit([starter["short"]], reps)]
    for r, row in starter["groups"]:
        for i in range(r):
            if n == 9 and r == 6:
                shifts = range(18*(i//2) + i%2, 18*(i//2+1), 2)
            else:
                shifts = range(i, m, r)
            fours.append(orbit(row, shifts))
    return pairs, fours


def rows(rounds):
    return ",\n".join(json.dumps(row, separators=(",", ":")) for row in rounds)


if __name__ == "__main__":
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    dest.mkdir(exist_ok=True)
    starters = json.loads(Path("starters.json").read_text())
    entries = []
    for name, starter in starters.items():
        pairs, fours = generate(int(name), starter)
        entry = ('{"pairs":[\n' + rows(pairs) + '],\n"fours":[\n' + rows(fours) + ']}')
        entries.append(json.dumps(name) + ": " + entry)
    (dest / "rounds.json").write_text("{\n" + ",\n".join(entries) + "\n}\n")

