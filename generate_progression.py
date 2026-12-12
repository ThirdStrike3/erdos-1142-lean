"""Generate checked residue filters and progression splits with no large bitmaps."""
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path


MODULI = tuple(p for p in range(2, 470)
               if all(p % d for d in range(2, isqrt(p) + 1)))
BASE = 558873012475635
CRITICAL = (83, 101, 107)
BANDS = range(77, 115)
EXTRA_SPLITS = {109: 7, 110: 17, 111: 17, 112: 41, 113: 149}


def row(multiplier, exponent, p):
    inverse = pow(multiplier, -1, p)
    witnesses = {}
    for k in range(1, exponent + 1):
        witnesses.setdefault(pow(2, k, p) * inverse % p, k)
    code = sum(k << (7 * r) for r, k in witnesses.items())
    residues = tuple(r for r in range(p) if r not in witnesses)
    return p, residues, code


def ranked_rows(multiplier, exponent):
    rows = [row(multiplier, exponent, p) for p in MODULI if gcd(multiplier, p) == 1]
    return sorted(rows, key=lambda item: (Fraction(len(item[1]), item[0]), item[0]))


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def lean_row(entry):
    p, residues, code = entry
    mask = sum(1 << r for r in residues)
    return f"⟨{p}, {mask}, {code}⟩"


def critical_source():
    lines = ["import Progression", "import Certificate77", "", "namespace Sieve",
             "set_option maxRecDepth 4096", ""]
    product = BASE
    for q in CRITICAL:
        lines.extend([
            f"private def forceRow{q} : ProgressionRow := {lean_row(row(1, q-1, q))}",
            f"private theorem forceCheck{q} : wideCheck 1 {q-1} forceRow{q} := by decide +kernel",
            f"theorem dvd{q} {{n : Nat}} (h : Clear n) (lo : 2^{q-1} + {q} < n) : {q} ∣ n :=",
            f"  wideForce h lo forceCheck{q} (by decide)",
            "",
            f"theorem dvd{product*q} {{n : Nat}} (h : Clear n) (lo : 2^{q-1} + {q} < n) :",
            f"    {product*q} ∣ n :=",
            f"  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:={product}) (n:={q}) (by decide +kernel)",
            f"    (dvd{product} h (by omega)) (dvd{q} h lo)",
            "",
            f"example : (2^{q-1} + {q} : Nat) - 2^{q-1} = {q} ∧",
            f"    (2^{q-1} + {q} : Nat) % {q} = 2^{q-1} % {q} := by decide +kernel",
            f"example : wideCheck 1 {q-2} forceRow{q} = false := by decide +kernel",
            "",
            f"#print axioms dvd{q}", f"#print axioms dvd{product*q}", "",
        ])
        product *= q
    return "\n".join(lines + ["end Sieve", ""])


def band_data(multiplier, exponent, width, max_tile_bits=1 << 19):
    rows = ranked_rows(multiplier, exponent)
    selected = [next(entry for entry in rows if entry[0] == 2)]
    remaining = [entry for entry in rows if entry not in selected]
    selected.extend(remaining[:2])
    remaining = remaining[2:]
    while width > max_tile_bits * prod(entry[0] for entry in selected):
        selected.append(remaining.pop(0))
    stride = 1
    splits = []
    for p, residues, _ in selected:
        splits.append((p, residues, pow(stride, -1, p)))
        stride *= p
    return selected + remaining[:55], splits, stride


def band_parameters(bit):
    thresholds = {q-1: q for q in CRITICAL}
    lower = 2**bit + thresholds.get(bit, 0)
    upper = 2**(bit+1) + thresholds.get(bit+1, 0)
    multiplier = BASE * prod(q for q in CRITICAL if bit >= q-1)
    first, stop = lower//multiplier + 1, upper//multiplier + 1
    exponent = bit if bit >= 87 and 2**bit + max(MODULI) < multiplier*first else bit-1
    return lower, upper, multiplier, exponent, first, stop


def tile_limit(bit):
    if bit == 107:
        return 1 << 24
    if 96 <= bit <= 106:
        return 1 << 23
    return 1 << 19


def band_plan(bit, multiplier, exponent, width):
    if bit not in EXTRA_SPLITS:
        return band_data(multiplier, exponent, width, tile_limit(bit))
    rows, splits, stride = band_data(multiplier, exponent, width, 1 << (bit-83))
    extra = next(row for row in rows[len(splits):] if row[0] == EXTRA_SPLITS[bit])
    p, residues, _ = extra
    terminal = [row for row in rows[len(splits):] if row[0] != p]
    return (rows[:len(splits)] + [extra] + terminal,
            splits + [(p, residues, pow(stride, -1, p))], stride*p)


def band_source(bit):
    lower, upper, multiplier, exponent, first, stop = band_parameters(bit)
    rows, splits, stride = band_plan(bit, multiplier, exponent, stop-first)
    width = (stop-first+stride-1)//stride
    lines = ["import CriticalPrimes", * (["import ProgressionFast"] if bit >= 94 else []), "", "namespace Sieve",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 0", "",
             "private def rows : List ProgressionRow := ["]
    lines.extend(f"  {lean_row(entry)}{',' if j+1 < len(rows) else ']'}"
                 for j, entry in enumerate(rows))
    def split_term(entry):
        p, residues, inverse = entry
        return f"⟨{p}, {lean_list(residues)}, {inverse}⟩"

    split_depth = 2
    if bit >= 96:
        while (width * prod(len(r) for _, r, _ in splits[split_depth:]) > 180_000_000
               and split_depth < len(splits)):
            split_depth += 1
    if bit >= 96:
        lines.extend(["", "set_option Elab.async false"])
        for level in range(split_depth, -1, -1):
            suffix = "[" + ", ".join(map(split_term, splits[level:])) + "]"
            lines.append(f"private def splits{level} : List Split := {suffix}")
    elif bit >= 89:
        lines.extend(["", "private def suffix : List Split := [" +
                      ", ".join(map(split_term, splits[2:])) + "]",
                      "private def splits : List Split := " +
                      " :: ".join([*map(split_term, splits[:2]), "suffix"])])
    else:
        lines.extend(["", "private def splits : List Split := [",
                      "  " + ",\n  ".join(map(split_term, splits)) + "]"])
    lines.extend(["", "private def tiles : List StridedRow := ["])
    for j, entry in enumerate(rows[len(splits):], len(splits)):
        p, residues, _ = entry
        kept = set(residues)
        mask = sum(1 << r for r in range(p) if (stride*r)%p in kept)
        depth = (((width+p-1)//p + 1)-1).bit_length()
        lines.append(f"  ⟨{lean_row(entry)}, {pow(stride, -1, p)}, {mask}, {depth}⟩"
                     + ("," if j+1 < len(rows) else "]"))
    if bit >= 96:
        lines.extend(["", f"private def leaf (a d : Nat) : Bool := shortBlock a d {stop} tiles == 0"])
        counter = 0

        def emit_cover(level, start, stride):
            nonlocal counter
            name = f"shard{counter}" if level else "allShards"
            counter += 1
            call = f"cover leaf {stop} splits{level} {start} {stride}"
            if level == split_depth or start >= stop:
                lines.append(f"private theorem {name} : {call} := by decide +kernel")
                return name, call
            p, residues, inverse = splits[level]
            children = [emit_cover(level+1, start+stride*((r-start)*inverse % p), stride*p)
                        for r in residues]
            conjunction = "true"
            for _, child in reversed(children):
                conjunction = f"({child} && {conjunction})"
            lines.extend([f"private theorem {name} : {call} := by",
                          "  apply cover_children",
                          f"  change {conjunction} = true",
                          "  simp only [Bool.and_eq_true, and_true]"])
            if children:
                proofs = [proof for proof, _ in children]
                proof = proofs[0] if len(proofs) == 1 else "⟨" + ", ".join(proofs) + "⟩"
                lines.append(f"  exact {proof}")
            else:
                lines[-1] = "  decide +kernel"
            return name, call

        emit_cover(0, first, 1)
    elif bit >= 89:
        evaluator = "shortBlock" if bit >= 94 else "stridedBlock"
        lines.extend(["", f"private def leaf (a d : Nat) : Bool := {evaluator} a d {stop} tiles == 0"])
        p0, residues0, inverse0 = splits[0]
        p1, residues1, inverse1 = splits[1]
        (r0,) = residues0
        a0 = first + ((r0-first)*inverse0) % p0
        starts = [a0+p0*(((r-a0)*inverse1) % p1) for r in residues1]
        calls = [f"cover leaf {stop} suffix {a} {p0*p1}" for a in starts]
        for j, call in enumerate(calls):
            lines.append(f"private theorem shard{j} : {call} := by decide +kernel")
        lines.extend(["", f"private theorem allShards : cover leaf {stop} splits {first} 1 := by",
                      "  apply cover_children",
                      "  simp only [List.all_cons, List.all_nil, Bool.and_true]",
                      "  apply cover_children"])
        if len(calls) > 1:
            conjunction = "true"
            for call in reversed(calls):
                conjunction = f"({call} && {conjunction})"
            lines.extend([f"  change {conjunction} = true",
                          "  simp only [Bool.and_eq_true, and_true]",
                          "  exact ⟨" + ", ".join(f"shard{j}" for j in range(len(calls))) + "⟩"])
        else:
            lines.extend(["  simp only [List.all_cons, List.all_nil, Bool.and_true]", "  exact shard0"])
    split_name = "splits0" if bit >= 96 else "splits"
    lines.extend([
        "",
        f"private theorem filtersOK : rows.all (validProgression {multiplier} {exponent} {first}) := by decide +kernel",
        f"private theorem splitsOK : splitChecks rows 1 {split_name} := by decide +kernel",
        f"private theorem tilesOK : tiles.all (stridedOK (finalStride 1 {split_name}) {width} rows) := by decide +kernel",
        "",
        f"theorem coverFrom{bit} : Covered {multiplier} {first} {stop} := by",
        ("  refine progressionShort " if bit >= 94 else "  refine progression ") +
        "filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_",
        "  exact allShards" if bit >= 89 else "  decide +kernel",
        "",
        f"theorem excludeFrom{bit} {{n : Nat}} (h : Clear n) (lo : {lower} < n) (hi : n ≤ {upper}) : False := by",
        f"  obtain ⟨i, rfl⟩ := dvd{multiplier} h (by omega)",
        f"  exact coverFrom{bit} i (by omega) (by omega) h",
        "",
        f"#print axioms coverFrom{bit}", f"#print axioms excludeFrom{bit}", "end Sieve", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    (root / "CriticalPrimes.lean").write_text(critical_source(), encoding="utf-8")
    for bit in BANDS:
        (root / f"CertificateFrom{bit}.lean").write_text(band_source(bit), encoding="utf-8")
