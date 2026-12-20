"""Generate checked residue filters and progression splits with no large bitmaps."""
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path


MODULI = tuple(p for p in range(2, 470)
               if all(p % d for d in range(2, isqrt(p) + 1)))
BASE = 558873012475635
CRITICAL = (83, 101, 107)
BANDS = range(77, 118)
PREFIX_MODULE_DEPTHS = {114: 2, 115: 2, 116: 2, 117: 2}
EXTRA_SPLITS = {108: 7, 109: 7, 110: 17, 111: 17, 112: 149, 113: 149, 114: 7, 115: 7, 116: 7, 117: 7}
EXTRA_SPLIT_POSITIONS = {108: 2, 110: 2, 115: 3}
# Per-band prefixes independently checked by the bounded sieve.
TERMINAL_COUNTS = {
    77: 21, 78: 23, 79: 29, 80: 29, 81: 27, 82: 26, 83: 26, 84: 24,
    85: 24, 86: 25, 87: 29, 88: 26, 89: 32, 90: 32, 91: 28, 92: 29,
    93: 29, 94: 36, 95: 35, 96: 39, 97: 32, 98: 34, 99: 32, 100: 35,
    101: 30, 102: 34, 103: 33, 104: 33, 105: 44, 106: 36, 107: 39, 108: 39,
    109: 39, 110: 39, 111: 37, 112: 46, 113: 41, 114: 43, 115: 43,
}


def row(multiplier, exponent, p):
    inverse = pow(multiplier, -1, p)
    forbidden = {pow(2, k, p) * inverse % p for k in range(1, exponent + 1)}
    residues = tuple(r for r in range(p) if r not in forbidden)
    return p, residues, inverse


def ranked_rows(multiplier, exponent):
    rows = [row(multiplier, exponent, p) for p in MODULI if gcd(multiplier, p) == 1]
    return sorted(rows, key=lambda item: (Fraction(len(item[1]), item[0]), item[0]))


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def lean_row(entry):
    p, residues, inverse = entry
    mask = sum(1 << r for r in residues)
    return f"⟨{p}, {mask}, {inverse}⟩"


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


def full_band_plan(bit, multiplier, exponent, width):
    if bit not in EXTRA_SPLITS:
        return band_data(multiplier, exponent, width, tile_limit(bit))
    max_tile_bits = 1 << (bit-83) if bit < 114 else 1 << 28
    rows, splits, _ = band_data(multiplier, exponent, width, max_tile_bits)
    split_rows, terminal = rows[:len(splits)], rows[len(splits):]
    extra = next(row for row in terminal if row[0] == EXTRA_SPLITS[bit])
    split_rows.insert(EXTRA_SPLIT_POSITIONS.get(bit, len(split_rows)), extra)
    terminal.remove(extra)
    stride = 1
    splits = []
    for prime, residues, _ in split_rows:
        splits.append((prime, residues, pow(stride, -1, prime)))
        stride *= prime
    if bit == 117:
        terminal.extend(row(multiplier, exponent, q)
                        for q in range(max(MODULI) + 1, 998)
                        if gcd(multiplier, q) == 1
                        and all(q % d for d in range(2, isqrt(q) + 1)))
    return split_rows + terminal, splits, stride


def band_plan(bit, multiplier, exponent, width):
    rows, splits, stride = full_band_plan(bit, multiplier, exponent, width)
    count = TERMINAL_COUNTS.get(bit, len(rows) - len(splits))
    return rows[:len(splits) + count], splits, stride


def table_check(theorem, table, function, count, row_type, sharded):
    if not sharded:
        return [f"private theorem {theorem} : {table}.all {function} := by decide +kernel"]

    # Discharge independent sublists, then prove they concatenate to the original.
    size = 8
    groups = [f"{theorem}Chunk{i}" for i in range((count + size - 1) // size)]
    lines = []
    for i, group in enumerate(groups):
        lines.extend([
            f"private def {group} : List {row_type} := ({table}.drop {i*size}).take {size}",
            f"private theorem {group}OK : {group}.all {function} := by decide +kernel",
        ])
    names = ", ".join(groups)
    checks = ", ".join(f"{group}OK" for group in groups)
    lines.extend([
        f"private theorem {theorem}List : [{names}].flatten = {table} := by rfl",
        f"private theorem {theorem} : {table}.all {function} := by",
        f"  rw [← {theorem}List]",
        f"  simp only [List.all_flatten, List.all_cons, List.all_nil, {checks}, Bool.and_true]",
    ])
    return lines


def band_source(bit, prefix_modules=None):
    lower, upper, multiplier, exponent, first, stop = band_parameters(bit)
    rows, splits, stride = band_plan(bit, multiplier, exponent, stop-first)
    width = (stop-first+stride-1)//stride
    lines = ["import CriticalPrimes", "import ProgressionFast", "", "namespace Sieve",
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
        namespace = f"Sieve.CertificateData{bit}"
        module = f"CertificateFrom{bit}"
        if prefix_modules is not None:
            prefix_modules[f"{module}Data"] = "\n".join(
                [line.replace("namespace Sieve", f"namespace {namespace}")
                     .replace("private def ", "def ") for line in lines]
                + [f"end {namespace}", ""])
            lines[:] = ["namespace Sieve", f"open {namespace}",
                        "set_option maxRecDepth 8192", "set_option maxHeartbeats 0",
                        "set_option Elab.async false", ""]
        counter = 0

        def finish_branch(level, index, name, call):
            if prefix_modules is None or level != PREFIX_MODULE_DEPTHS[bit]:
                return name, call
            new_name = f"coverFrom{bit}Prefix{len(prefix_modules)-1}"
            prefix = f"{module}Prefix{len(prefix_modules)-1}"
            fragment = lines[index:]
            del lines[index:]
            declaration = next(j for j, line in enumerate(fragment)
                               if line.startswith(f"private theorem {name} :"))
            fragment[declaration] = fragment[declaration].replace(
                f"private theorem {name} :", f"theorem {new_name} :", 1)
            prefix_modules[prefix] = "\n".join(
                [f"import {module}Data", *lines[:6], *fragment,
                 f"#print axioms {new_name}", "end Sieve", ""])
            return new_name, call


        def emit_cover(level, start, stride):
            nonlocal counter
            index = len(lines)
            name = f"shard{counter}" if level else "allShards"
            counter += 1
            call = f"cover leaf {stop} splits{level} {start} {stride}"
            if level == split_depth or start >= stop:
                lines.append(f"private theorem {name} : {call} := by decide +kernel")
                return finish_branch(level, index, name, call)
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
            return finish_branch(level, index, name, call)

        emit_cover(0, first, 1)
    elif bit >= 89:
        lines.extend(["", f"private def leaf (a d : Nat) : Bool := shortBlock a d {stop} tiles == 0"])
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
        *table_check("filtersOK", "rows", f"(validProgression {multiplier} {exponent} {first})",
                     len(rows), "ProgressionRow", bit >= 116),
        f"private theorem splitsOK : splitChecks rows 1 {split_name} := by decide +kernel",
        *table_check("tilesOK", "tiles", f"(stridedOK (finalStride 1 {split_name}) {width} rows)",
                     len(rows) - len(splits), "StridedRow", bit >= 116),
        "",
        f"theorem coverFrom{bit} : Covered {multiplier} {first} {stop} := by",
        "  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_",
        "  exact allShards" if bit >= 89 else "  decide +kernel",
        "",
        f"theorem excludeFrom{bit} {{n : Nat}} (h : Clear n) (lo : {lower} < n) (hi : n ≤ {upper}) : False := by",
        f"  obtain ⟨i, rfl⟩ := dvd{multiplier} h (by omega)",
        f"  exact coverFrom{bit} i (by omega) (by omega) h",
        "",
        f"#print axioms coverFrom{bit}", f"#print axioms excludeFrom{bit}", "end Sieve", "",
    ])
    return "\n".join(lines)


def certificate_modules(bit):
    stem = f"CertificateFrom{bit}"
    if bit not in PREFIX_MODULE_DEPTHS:
        return [stem]
    _, _, m, k, first, stop = band_parameters(bit)
    _, splits, _ = band_plan(bit, m, k, stop-first)
    count = prod(len(residues) for _, residues, _ in splits[:PREFIX_MODULE_DEPTHS[bit]])
    return [f"{stem}Data"] + [f"{stem}Prefix{i}" for i in range(count)] + [stem]


def certificate_sources(bit):
    stem = f"CertificateFrom{bit}"
    if bit not in PREFIX_MODULE_DEPTHS:
        yield stem, band_source(bit)
        return
    prefix_modules = {}
    source = band_source(bit, prefix_modules)
    yield from prefix_modules.items()
    imports = "\n".join(f"import {module}" for module in prefix_modules)
    yield stem, imports + "\n\n" + source


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    (root / "CriticalPrimes.lean").write_bytes(critical_source().encode())
    for bit in BANDS:
        for module, source in certificate_sources(bit):
            (root / f"{module}.lean").write_bytes(source.encode())
