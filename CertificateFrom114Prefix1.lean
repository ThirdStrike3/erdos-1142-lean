import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard29 : cover leaf 82861562632926 splits3 41430781328197 36418 := by decide +kernel
private theorem shard30 : cover leaf 82861562632926 splits3 41430781335009 36418 := by decide +kernel
private theorem shard31 : cover leaf 82861562632926 splits3 41430781341821 36418 := by decide +kernel
private theorem shard32 : cover leaf 82861562632926 splits3 41430781319027 36418 := by decide +kernel
private theorem shard33 : cover leaf 82861562632926 splits3 41430781346275 36418 := by decide +kernel
private theorem shard34 : cover leaf 82861562632926 splits3 41430781327935 36418 := by decide +kernel
private theorem shard35 : cover leaf 82861562632926 splits3 41430781327673 36418 := by decide +kernel
private theorem shard36 : cover leaf 82861562632926 splits3 41430781348109 36418 := by decide +kernel
private theorem shard37 : cover leaf 82861562632926 splits3 41430781347847 36418 := by decide +kernel
private theorem shard38 : cover leaf 82861562632926 splits3 41430781320337 36418 := by decide +kernel
private theorem shard39 : cover leaf 82861562632926 splits3 41430781327149 36418 := by decide +kernel
private theorem shard40 : cover leaf 82861562632926 splits3 41430781333961 36418 := by decide +kernel
private theorem shard41 : cover leaf 82861562632926 splits3 41430781347585 36418 := by decide +kernel
private theorem shard42 : cover leaf 82861562632926 splits3 41430781331603 36418 := by decide +kernel
private theorem shard43 : cover leaf 82861562632926 splits3 41430781338153 36418 := by decide +kernel
private theorem shard44 : cover leaf 82861562632926 splits3 41430781319813 36418 := by decide +kernel
private theorem shard45 : cover leaf 82861562632926 splits3 41430781324267 36418 := by decide +kernel
private theorem shard46 : cover leaf 82861562632926 splits3 41430781331079 36418 := by decide +kernel
private theorem shard47 : cover leaf 82861562632926 splits3 41430781337891 36418 := by decide +kernel
private theorem shard48 : cover leaf 82861562632926 splits3 41430781333175 36418 := by decide +kernel
private theorem shard49 : cover leaf 82861562632926 splits3 41430781324005 36418 := by decide +kernel
private theorem shard50 : cover leaf 82861562632926 splits3 41430781351253 36418 := by decide +kernel
private theorem shard51 : cover leaf 82861562632926 splits3 41430781348895 36418 := by decide +kernel
private theorem shard52 : cover leaf 82861562632926 splits3 41430781326101 36418 := by decide +kernel
private theorem shard53 : cover leaf 82861562632926 splits3 41430781339725 36418 := by decide +kernel
theorem coverFrom114Prefix1 : cover leaf 82861562632926 splits2 41430781316669 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781328197 36418 && (cover leaf 82861562632926 splits3 41430781335009 36418 && (cover leaf 82861562632926 splits3 41430781341821 36418 && (cover leaf 82861562632926 splits3 41430781319027 36418 && (cover leaf 82861562632926 splits3 41430781346275 36418 && (cover leaf 82861562632926 splits3 41430781327935 36418 && (cover leaf 82861562632926 splits3 41430781327673 36418 && (cover leaf 82861562632926 splits3 41430781348109 36418 && (cover leaf 82861562632926 splits3 41430781347847 36418 && (cover leaf 82861562632926 splits3 41430781320337 36418 && (cover leaf 82861562632926 splits3 41430781327149 36418 && (cover leaf 82861562632926 splits3 41430781333961 36418 && (cover leaf 82861562632926 splits3 41430781347585 36418 && (cover leaf 82861562632926 splits3 41430781331603 36418 && (cover leaf 82861562632926 splits3 41430781338153 36418 && (cover leaf 82861562632926 splits3 41430781319813 36418 && (cover leaf 82861562632926 splits3 41430781324267 36418 && (cover leaf 82861562632926 splits3 41430781331079 36418 && (cover leaf 82861562632926 splits3 41430781337891 36418 && (cover leaf 82861562632926 splits3 41430781333175 36418 && (cover leaf 82861562632926 splits3 41430781324005 36418 && (cover leaf 82861562632926 splits3 41430781351253 36418 && (cover leaf 82861562632926 splits3 41430781348895 36418 && (cover leaf 82861562632926 splits3 41430781326101 36418 && (cover leaf 82861562632926 splits3 41430781339725 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard29, shard30, shard31, shard32, shard33, shard34, shard35, shard36, shard37, shard38, shard39, shard40, shard41, shard42, shard43, shard44, shard45, shard46, shard47, shard48, shard49, shard50, shard51, shard52, shard53⟩
#print axioms coverFrom114Prefix1
end Sieve
