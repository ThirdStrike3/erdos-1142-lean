import CertificateFrom117Data
import CertificateFrom117Prefix0
import CertificateFrom117Prefix1
import CertificateFrom117Prefix2
import CertificateFrom117Prefix3
import CertificateFrom117Prefix4
import CertificateFrom117Prefix5
import CertificateFrom117Prefix6
import CertificateFrom117Prefix7
import CertificateFrom117Prefix8
import CertificateFrom117Prefix9
import CertificateFrom117Prefix10
import CertificateFrom117Prefix11
import CertificateFrom117Prefix12
import CertificateFrom117Prefix13

namespace Sieve
open Sieve.CertificateData117
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard1 : cover leaf 662892501063403 splits1 331446250531703 2 := by
  apply cover_children
  change (cover leaf 662892501063403 splits2 331446250531791 262 && (cover leaf 662892501063403 splits2 331446250531937 262 && (cover leaf 662892501063403 splits2 331446250531821 262 && (cover leaf 662892501063403 splits2 331446250531955 262 && (cover leaf 662892501063403 splits2 331446250531963 262 && (cover leaf 662892501063403 splits2 331446250531703 262 && (cover leaf 662892501063403 splits2 331446250531851 262 && (cover leaf 662892501063403 splits2 331446250531857 262 && (cover leaf 662892501063403 splits2 331446250531733 262 && (cover leaf 662892501063403 splits2 331446250531873 262 && (cover leaf 662892501063403 splits2 331446250531877 262 && (cover leaf 662892501063403 splits2 331446250531747 262 && (cover leaf 662892501063403 splits2 331446250531769 262 && (cover leaf 662892501063403 splits2 331446250531911 262 && true)))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨coverFrom117Prefix0, coverFrom117Prefix1, coverFrom117Prefix2, coverFrom117Prefix3, coverFrom117Prefix4, coverFrom117Prefix5, coverFrom117Prefix6, coverFrom117Prefix7, coverFrom117Prefix8, coverFrom117Prefix9, coverFrom117Prefix10, coverFrom117Prefix11, coverFrom117Prefix12, coverFrom117Prefix13⟩
private theorem allShards : cover leaf 662892501063403 splits0 331446250531702 1 := by
  apply cover_children
  change (cover leaf 662892501063403 splits1 331446250531703 2 && true) = true
  simp only [Bool.and_eq_true, and_true]
  exact shard1

private def filtersOKChunk0 : List ProgressionRow := (rows.drop 0).take 8
private theorem filtersOKChunk0OK : filtersOKChunk0.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk1 : List ProgressionRow := (rows.drop 8).take 8
private theorem filtersOKChunk1OK : filtersOKChunk1.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk2 : List ProgressionRow := (rows.drop 16).take 8
private theorem filtersOKChunk2OK : filtersOKChunk2.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk3 : List ProgressionRow := (rows.drop 24).take 8
private theorem filtersOKChunk3OK : filtersOKChunk3.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk4 : List ProgressionRow := (rows.drop 32).take 8
private theorem filtersOKChunk4OK : filtersOKChunk4.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk5 : List ProgressionRow := (rows.drop 40).take 8
private theorem filtersOKChunk5OK : filtersOKChunk5.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk6 : List ProgressionRow := (rows.drop 48).take 8
private theorem filtersOKChunk6OK : filtersOKChunk6.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk7 : List ProgressionRow := (rows.drop 56).take 8
private theorem filtersOKChunk7OK : filtersOKChunk7.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk8 : List ProgressionRow := (rows.drop 64).take 8
private theorem filtersOKChunk8OK : filtersOKChunk8.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk9 : List ProgressionRow := (rows.drop 72).take 8
private theorem filtersOKChunk9OK : filtersOKChunk9.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk10 : List ProgressionRow := (rows.drop 80).take 8
private theorem filtersOKChunk10OK : filtersOKChunk10.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk11 : List ProgressionRow := (rows.drop 88).take 8
private theorem filtersOKChunk11OK : filtersOKChunk11.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk12 : List ProgressionRow := (rows.drop 96).take 8
private theorem filtersOKChunk12OK : filtersOKChunk12.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk13 : List ProgressionRow := (rows.drop 104).take 8
private theorem filtersOKChunk13OK : filtersOKChunk13.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk14 : List ProgressionRow := (rows.drop 112).take 8
private theorem filtersOKChunk14OK : filtersOKChunk14.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk15 : List ProgressionRow := (rows.drop 120).take 8
private theorem filtersOKChunk15OK : filtersOKChunk15.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private def filtersOKChunk16 : List ProgressionRow := (rows.drop 128).take 8
private theorem filtersOKChunk16OK : filtersOKChunk16.all (validProgression 501298473603407557935 117 331446250531702) := by decide +kernel
private theorem filtersOKList : [filtersOKChunk0, filtersOKChunk1, filtersOKChunk2, filtersOKChunk3, filtersOKChunk4, filtersOKChunk5, filtersOKChunk6, filtersOKChunk7, filtersOKChunk8, filtersOKChunk9, filtersOKChunk10, filtersOKChunk11, filtersOKChunk12, filtersOKChunk13, filtersOKChunk14, filtersOKChunk15, filtersOKChunk16].flatten = rows := by rfl
private theorem filtersOK : rows.all (validProgression 501298473603407557935 117 331446250531702) := by
  rw [← filtersOKList]
  simp only [List.all_flatten, List.all_cons, List.all_nil, filtersOKChunk0OK, filtersOKChunk1OK, filtersOKChunk2OK, filtersOKChunk3OK, filtersOKChunk4OK, filtersOKChunk5OK, filtersOKChunk6OK, filtersOKChunk7OK, filtersOKChunk8OK, filtersOKChunk9OK, filtersOKChunk10OK, filtersOKChunk11OK, filtersOKChunk12OK, filtersOKChunk13OK, filtersOKChunk14OK, filtersOKChunk15OK, filtersOKChunk16OK, Bool.and_true]
private theorem splitsOK : splitChecks rows 1 splits0 := by decide +kernel
private def tilesOKChunk0 : List StridedRow := (tiles.drop 0).take 8
private theorem tilesOKChunk0OK : tilesOKChunk0.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk1 : List StridedRow := (tiles.drop 8).take 8
private theorem tilesOKChunk1OK : tilesOKChunk1.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk2 : List StridedRow := (tiles.drop 16).take 8
private theorem tilesOKChunk2OK : tilesOKChunk2.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk3 : List StridedRow := (tiles.drop 24).take 8
private theorem tilesOKChunk3OK : tilesOKChunk3.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk4 : List StridedRow := (tiles.drop 32).take 8
private theorem tilesOKChunk4OK : tilesOKChunk4.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk5 : List StridedRow := (tiles.drop 40).take 8
private theorem tilesOKChunk5OK : tilesOKChunk5.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk6 : List StridedRow := (tiles.drop 48).take 8
private theorem tilesOKChunk6OK : tilesOKChunk6.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk7 : List StridedRow := (tiles.drop 56).take 8
private theorem tilesOKChunk7OK : tilesOKChunk7.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk8 : List StridedRow := (tiles.drop 64).take 8
private theorem tilesOKChunk8OK : tilesOKChunk8.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk9 : List StridedRow := (tiles.drop 72).take 8
private theorem tilesOKChunk9OK : tilesOKChunk9.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk10 : List StridedRow := (tiles.drop 80).take 8
private theorem tilesOKChunk10OK : tilesOKChunk10.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk11 : List StridedRow := (tiles.drop 88).take 8
private theorem tilesOKChunk11OK : tilesOKChunk11.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk12 : List StridedRow := (tiles.drop 96).take 8
private theorem tilesOKChunk12OK : tilesOKChunk12.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk13 : List StridedRow := (tiles.drop 104).take 8
private theorem tilesOKChunk13OK : tilesOKChunk13.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk14 : List StridedRow := (tiles.drop 112).take 8
private theorem tilesOKChunk14OK : tilesOKChunk14.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk15 : List StridedRow := (tiles.drop 120).take 8
private theorem tilesOKChunk15OK : tilesOKChunk15.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private def tilesOKChunk16 : List StridedRow := (tiles.drop 128).take 8
private theorem tilesOKChunk16OK : tilesOKChunk16.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by decide +kernel
private theorem tilesOKList : [tilesOKChunk0, tilesOKChunk1, tilesOKChunk2, tilesOKChunk3, tilesOKChunk4, tilesOKChunk5, tilesOKChunk6, tilesOKChunk7, tilesOKChunk8, tilesOKChunk9, tilesOKChunk10, tilesOKChunk11, tilesOKChunk12, tilesOKChunk13, tilesOKChunk14, tilesOKChunk15, tilesOKChunk16].flatten = tiles := by rfl
private theorem tilesOK : tiles.all (stridedOK (finalStride 1 splits0) 8725950 rows) := by
  rw [← tilesOKList]
  simp only [List.all_flatten, List.all_cons, List.all_nil, tilesOKChunk0OK, tilesOKChunk1OK, tilesOKChunk2OK, tilesOKChunk3OK, tilesOKChunk4OK, tilesOKChunk5OK, tilesOKChunk6OK, tilesOKChunk7OK, tilesOKChunk8OK, tilesOKChunk9OK, tilesOKChunk10OK, tilesOKChunk11OK, tilesOKChunk12OK, tilesOKChunk13OK, tilesOKChunk14OK, tilesOKChunk15OK, tilesOKChunk16OK, Bool.and_true]

theorem coverFrom117 : Covered 501298473603407557935 331446250531702 662892501063403 := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact allShards

theorem excludeFrom117 {n : Nat} (h : Clear n) (lo : 166153499473114484112975882535043072 < n) (hi : n ≤ 332306998946228968225951765070086144) : False := by
  obtain ⟨i, rfl⟩ := dvd501298473603407557935 h (by omega)
  exact coverFrom117 i (by omega) (by omega) h

#print axioms coverFrom117
#print axioms excludeFrom117
end Sieve
