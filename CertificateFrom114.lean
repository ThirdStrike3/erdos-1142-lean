import CertificateFrom114Data
import CertificateFrom114Prefix0
import CertificateFrom114Prefix1
import CertificateFrom114Prefix2
import CertificateFrom114Prefix3
import CertificateFrom114Prefix4
import CertificateFrom114Prefix5
import CertificateFrom114Prefix6
import CertificateFrom114Prefix7
import CertificateFrom114Prefix8
import CertificateFrom114Prefix9
import CertificateFrom114Prefix10
import CertificateFrom114Prefix11
import CertificateFrom114Prefix12
import CertificateFrom114Prefix13
import CertificateFrom114Prefix14
import CertificateFrom114Prefix15
import CertificateFrom114Prefix16

namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard1 : cover leaf 82861562632926 splits1 41430781316463 2 := by
  apply cover_children
  change (cover leaf 82861562632926 splits2 41430781316523 262 && (cover leaf 82861562632926 splits2 41430781316669 262 && (cover leaf 82861562632926 splits2 41430781316553 262 && (cover leaf 82861562632926 splits2 41430781316687 262 && (cover leaf 82861562632926 splits2 41430781316695 262 && (cover leaf 82861562632926 splits2 41430781316697 262 && (cover leaf 82861562632926 splits2 41430781316705 262 && (cover leaf 82861562632926 splits2 41430781316583 262 && (cover leaf 82861562632926 splits2 41430781316589 262 && (cover leaf 82861562632926 splits2 41430781316465 262 && (cover leaf 82861562632926 splits2 41430781316605 262 && (cover leaf 82861562632926 splits2 41430781316609 262 && (cover leaf 82861562632926 splits2 41430781316479 262 && (cover leaf 82861562632926 splits2 41430781316483 262 && (cover leaf 82861562632926 splits2 41430781316625 262 && (cover leaf 82861562632926 splits2 41430781316501 262 && (cover leaf 82861562632926 splits2 41430781316643 262 && true))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨coverFrom114Prefix0, coverFrom114Prefix1, coverFrom114Prefix2, coverFrom114Prefix3, coverFrom114Prefix4, coverFrom114Prefix5, coverFrom114Prefix6, coverFrom114Prefix7, coverFrom114Prefix8, coverFrom114Prefix9, coverFrom114Prefix10, coverFrom114Prefix11, coverFrom114Prefix12, coverFrom114Prefix13, coverFrom114Prefix14, coverFrom114Prefix15, coverFrom114Prefix16⟩
private theorem allShards : cover leaf 82861562632926 splits0 41430781316463 1 := by
  apply cover_children
  change (cover leaf 82861562632926 splits1 41430781316463 2 && true) = true
  simp only [Bool.and_eq_true, and_true]
  exact shard1

private theorem filtersOK : rows.all (validProgression 501298473603407557935 114 41430781316463) := by decide +kernel
private theorem splitsOK : splitChecks rows 1 splits0 := by decide +kernel
private theorem tilesOK : tiles.all (stridedOK (finalStride 1 splits0) 1090744 rows) := by decide +kernel

theorem coverFrom114 : Covered 501298473603407557935 41430781316463 82861562632926 := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact allShards

theorem excludeFrom114 {n : Nat} (h : Clear n) (lo : 20769187434139310514121985316880384 < n) (hi : n ≤ 41538374868278621028243970633760768) : False := by
  obtain ⟨i, rfl⟩ := dvd501298473603407557935 h (by omega)
  exact coverFrom114 i (by omega) (by omega) h

#print axioms coverFrom114
#print axioms excludeFrom114
end Sieve
