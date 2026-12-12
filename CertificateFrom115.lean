import CertificateFrom115Data
import CertificateFrom115Prefix0
import CertificateFrom115Prefix1
import CertificateFrom115Prefix2
import CertificateFrom115Prefix3
import CertificateFrom115Prefix4
import CertificateFrom115Prefix5
import CertificateFrom115Prefix6
import CertificateFrom115Prefix7
import CertificateFrom115Prefix8
import CertificateFrom115Prefix9
import CertificateFrom115Prefix10
import CertificateFrom115Prefix11
import CertificateFrom115Prefix12
import CertificateFrom115Prefix13
import CertificateFrom115Prefix14
import CertificateFrom115Prefix15

namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard1 : cover leaf 165723125265851 splits1 82861562632927 2 := by
  apply cover_children
  change (cover leaf 165723125265851 splits2 82861562633177 262 && (cover leaf 165723125265851 splits2 82861562633061 262 && (cover leaf 165723125265851 splits2 82861562632945 262 && (cover leaf 165723125265851 splits2 82861562633079 262 && (cover leaf 165723125265851 splits2 82861562633087 262 && (cover leaf 165723125265851 splits2 82861562633089 262 && (cover leaf 165723125265851 splits2 82861562633097 262 && (cover leaf 165723125265851 splits2 82861562632975 262 && (cover leaf 165723125265851 splits2 82861562632981 262 && (cover leaf 165723125265851 splits2 82861562633119 262 && (cover leaf 165723125265851 splits2 82861562632997 262 && (cover leaf 165723125265851 splits2 82861562633001 262 && (cover leaf 165723125265851 splits2 82861562633133 262 && (cover leaf 165723125265851 splits2 82861562633017 262 && (cover leaf 165723125265851 splits2 82861562633155 262 && (cover leaf 165723125265851 splits2 82861562633035 262 && true)))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨coverFrom115Prefix0, coverFrom115Prefix1, coverFrom115Prefix2, coverFrom115Prefix3, coverFrom115Prefix4, coverFrom115Prefix5, coverFrom115Prefix6, coverFrom115Prefix7, coverFrom115Prefix8, coverFrom115Prefix9, coverFrom115Prefix10, coverFrom115Prefix11, coverFrom115Prefix12, coverFrom115Prefix13, coverFrom115Prefix14, coverFrom115Prefix15⟩
private theorem allShards : cover leaf 165723125265851 splits0 82861562632926 1 := by
  apply cover_children
  change (cover leaf 165723125265851 splits1 82861562632927 2 && true) = true
  simp only [Bool.and_eq_true, and_true]
  exact shard1

private theorem filtersOK : rows.all (validProgression 501298473603407557935 115 82861562632926) := by decide +kernel
private theorem splitsOK : splitChecks rows 1 splits0 := by decide +kernel
private theorem tilesOK : tiles.all (stridedOK (finalStride 1 splits0) 2181488 rows) := by decide +kernel

theorem coverFrom115 : Covered 501298473603407557935 82861562632926 165723125265851 := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact allShards

theorem excludeFrom115 {n : Nat} (h : Clear n) (lo : 41538374868278621028243970633760768 < n) (hi : n ≤ 83076749736557242056487941267521536) : False := by
  obtain ⟨i, rfl⟩ := dvd501298473603407557935 h (by omega)
  exact coverFrom115 i (by omega) (by omega) h

#print axioms coverFrom115
#print axioms excludeFrom115
end Sieve
