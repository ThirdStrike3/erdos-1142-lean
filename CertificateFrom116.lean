import CertificateFrom116Data
import CertificateFrom116Prefix0
import CertificateFrom116Prefix1
import CertificateFrom116Prefix2
import CertificateFrom116Prefix3
import CertificateFrom116Prefix4
import CertificateFrom116Prefix5
import CertificateFrom116Prefix6
import CertificateFrom116Prefix7
import CertificateFrom116Prefix8
import CertificateFrom116Prefix9
import CertificateFrom116Prefix10
import CertificateFrom116Prefix11
import CertificateFrom116Prefix12
import CertificateFrom116Prefix13
import CertificateFrom116Prefix14

namespace Sieve
open Sieve.CertificateData116
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard1 : cover leaf 331446250531702 splits1 165723125265851 2 := by
  apply cover_children
  change (cover leaf 331446250531702 splits2 165723125265961 262 && (cover leaf 331446250531702 splits2 165723125266107 262 && (cover leaf 331446250531702 splits2 165723125265991 262 && (cover leaf 331446250531702 splits2 165723125265863 262 && (cover leaf 331446250531702 splits2 165723125265871 262 && (cover leaf 331446250531702 splits2 165723125265873 262 && (cover leaf 331446250531702 splits2 165723125266021 262 && (cover leaf 331446250531702 splits2 165723125266027 262 && (cover leaf 331446250531702 splits2 165723125265903 262 && (cover leaf 331446250531702 splits2 165723125266043 262 && (cover leaf 331446250531702 splits2 165723125266047 262 && (cover leaf 331446250531702 splits2 165723125265917 262 && (cover leaf 331446250531702 splits2 165723125266063 262 && (cover leaf 331446250531702 splits2 165723125265939 262 && (cover leaf 331446250531702 splits2 165723125266081 262 && true))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨coverFrom116Prefix0, coverFrom116Prefix1, coverFrom116Prefix2, coverFrom116Prefix3, coverFrom116Prefix4, coverFrom116Prefix5, coverFrom116Prefix6, coverFrom116Prefix7, coverFrom116Prefix8, coverFrom116Prefix9, coverFrom116Prefix10, coverFrom116Prefix11, coverFrom116Prefix12, coverFrom116Prefix13, coverFrom116Prefix14⟩
private theorem allShards : cover leaf 331446250531702 splits0 165723125265851 1 := by
  apply cover_children
  change (cover leaf 331446250531702 splits1 165723125265851 2 && true) = true
  simp only [Bool.and_eq_true, and_true]
  exact shard1

private def filtersOKChunk0 : List ProgressionRow := (rows.drop 0).take 8
private theorem filtersOKChunk0OK : filtersOKChunk0.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk1 : List ProgressionRow := (rows.drop 8).take 8
private theorem filtersOKChunk1OK : filtersOKChunk1.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk2 : List ProgressionRow := (rows.drop 16).take 8
private theorem filtersOKChunk2OK : filtersOKChunk2.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk3 : List ProgressionRow := (rows.drop 24).take 8
private theorem filtersOKChunk3OK : filtersOKChunk3.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk4 : List ProgressionRow := (rows.drop 32).take 8
private theorem filtersOKChunk4OK : filtersOKChunk4.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk5 : List ProgressionRow := (rows.drop 40).take 8
private theorem filtersOKChunk5OK : filtersOKChunk5.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk6 : List ProgressionRow := (rows.drop 48).take 8
private theorem filtersOKChunk6OK : filtersOKChunk6.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private def filtersOKChunk7 : List ProgressionRow := (rows.drop 56).take 8
private theorem filtersOKChunk7OK : filtersOKChunk7.all (validProgression 501298473603407557935 116 165723125265851) := by decide +kernel
private theorem filtersOKList : [filtersOKChunk0, filtersOKChunk1, filtersOKChunk2, filtersOKChunk3, filtersOKChunk4, filtersOKChunk5, filtersOKChunk6, filtersOKChunk7].flatten = rows := by rfl
private theorem filtersOK : rows.all (validProgression 501298473603407557935 116 165723125265851) := by
  rw [← filtersOKList]
  simp only [List.all_flatten, List.all_cons, List.all_nil, filtersOKChunk0OK, filtersOKChunk1OK, filtersOKChunk2OK, filtersOKChunk3OK, filtersOKChunk4OK, filtersOKChunk5OK, filtersOKChunk6OK, filtersOKChunk7OK, Bool.and_true]
private theorem splitsOK : splitChecks rows 1 splits0 := by decide +kernel
private def tilesOKChunk0 : List StridedRow := (tiles.drop 0).take 8
private theorem tilesOKChunk0OK : tilesOKChunk0.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk1 : List StridedRow := (tiles.drop 8).take 8
private theorem tilesOKChunk1OK : tilesOKChunk1.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk2 : List StridedRow := (tiles.drop 16).take 8
private theorem tilesOKChunk2OK : tilesOKChunk2.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk3 : List StridedRow := (tiles.drop 24).take 8
private theorem tilesOKChunk3OK : tilesOKChunk3.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk4 : List StridedRow := (tiles.drop 32).take 8
private theorem tilesOKChunk4OK : tilesOKChunk4.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk5 : List StridedRow := (tiles.drop 40).take 8
private theorem tilesOKChunk5OK : tilesOKChunk5.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private def tilesOKChunk6 : List StridedRow := (tiles.drop 48).take 8
private theorem tilesOKChunk6OK : tilesOKChunk6.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by decide +kernel
private theorem tilesOKList : [tilesOKChunk0, tilesOKChunk1, tilesOKChunk2, tilesOKChunk3, tilesOKChunk4, tilesOKChunk5, tilesOKChunk6].flatten = tiles := by rfl
private theorem tilesOK : tiles.all (stridedOK (finalStride 1 splits0) 4362975 rows) := by
  rw [← tilesOKList]
  simp only [List.all_flatten, List.all_cons, List.all_nil, tilesOKChunk0OK, tilesOKChunk1OK, tilesOKChunk2OK, tilesOKChunk3OK, tilesOKChunk4OK, tilesOKChunk5OK, tilesOKChunk6OK, Bool.and_true]

theorem coverFrom116 : Covered 501298473603407557935 165723125265851 331446250531702 := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact allShards

theorem excludeFrom116 {n : Nat} (h : Clear n) (lo : 83076749736557242056487941267521536 < n) (hi : n ≤ 166153499473114484112975882535043072) : False := by
  obtain ⟨i, rfl⟩ := dvd501298473603407557935 h (by omega)
  exact coverFrom116 i (by omega) (by omega) h

#print axioms coverFrom116
#print axioms excludeFrom116
end Sieve
