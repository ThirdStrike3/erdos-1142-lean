import Progression
import Certificate77

namespace Sieve
set_option maxRecDepth 4096

private def forceRow83 : ProgressionRow := ⟨83, 1, 2555543713467531747828437720441095042874980639374886588738591595777779919170411029670067094796184499257313571328840787801963244770986981389025805075555551888575878423872825600⟩
private theorem forceCheck83 : wideCheck 1 82 forceRow83 := by decide +kernel
theorem dvd83 {n : Nat} (h : Clear n) (lo : 2^82 + 83 < n) : 83 ∣ n :=
  wideForce h lo forceCheck83 (by decide)

theorem dvd46386460035477705 {n : Nat} (h : Clear n) (lo : 2^82 + 83 < n) :
    46386460035477705 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=558873012475635) (n:=83) (by decide +kernel)
    (dvd558873012475635 h (by omega)) (dvd83 h lo)

example : (2^82 + 83 : Nat) - 2^82 = 83 ∧
    (2^82 + 83 : Nat) % 83 = 2^82 % 83 := by decide +kernel
example : wideCheck 1 81 forceRow83 = false := by decide +kernel

#print axioms dvd83
#print axioms dvd46386460035477705

private def forceRow101 : ProgressionRow := ⟨101, 1, 265108862367879744610532869470834547417478245554332858828772478011531419675346532047747790978750040625081950508828212620855207124350468432766700133175875650205983014505954648874846446644437727609138747169478570496⟩
private theorem forceCheck101 : wideCheck 1 100 forceRow101 := by decide +kernel
theorem dvd101 {n : Nat} (h : Clear n) (lo : 2^100 + 101 < n) : 101 ∣ n :=
  wideForce h lo forceCheck101 (by decide)

theorem dvd4685032463583248205 {n : Nat} (h : Clear n) (lo : 2^100 + 101 < n) :
    4685032463583248205 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=46386460035477705) (n:=101) (by decide +kernel)
    (dvd46386460035477705 h (by omega)) (dvd101 h lo)

example : (2^100 + 101 : Nat) - 2^100 = 101 ∧
    (2^100 + 101 : Nat) % 101 = 2^100 % 101 := by decide +kernel
example : wideCheck 1 99 forceRow101 = false := by decide +kernel

#print axioms dvd101
#print axioms dvd4685032463583248205

private def forceRow107 : ProgressionRow := ⟨107, 1, 1235903496248625917448621063331264993838677007789179410126432651841221146115384221115699388656647270746491764208386564565275501097159808465496780856503895234521490860154218892412441917374176721297554725374102821933436039623936⟩
private theorem forceCheck107 : wideCheck 1 106 forceRow107 := by decide +kernel
theorem dvd107 {n : Nat} (h : Clear n) (lo : 2^106 + 107 < n) : 107 ∣ n :=
  wideForce h lo forceCheck107 (by decide)

theorem dvd501298473603407557935 {n : Nat} (h : Clear n) (lo : 2^106 + 107 < n) :
    501298473603407557935 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=4685032463583248205) (n:=107) (by decide +kernel)
    (dvd4685032463583248205 h (by omega)) (dvd107 h lo)

example : (2^106 + 107 : Nat) - 2^106 = 107 ∧
    (2^106 + 107 : Nat) % 107 = 2^106 % 107 := by decide +kernel
example : wideCheck 1 105 forceRow107 = false := by decide +kernel

#print axioms dvd107
#print axioms dvd501298473603407557935

end Sieve
