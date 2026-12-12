import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard211 : cover leaf 82861562632926 splits3 41430781326807 36418 := by decide +kernel
private theorem shard212 : cover leaf 82861562632926 splits3 41430781333619 36418 := by decide +kernel
private theorem shard213 : cover leaf 82861562632926 splits3 41430781340431 36418 := by decide +kernel
private theorem shard214 : cover leaf 82861562632926 splits3 41430781317637 36418 := by decide +kernel
private theorem shard215 : cover leaf 82861562632926 splits3 41430781344885 36418 := by decide +kernel
private theorem shard216 : cover leaf 82861562632926 splits3 41430781326545 36418 := by decide +kernel
private theorem shard217 : cover leaf 82861562632926 splits3 41430781326283 36418 := by decide +kernel
private theorem shard218 : cover leaf 82861562632926 splits3 41430781346719 36418 := by decide +kernel
private theorem shard219 : cover leaf 82861562632926 splits3 41430781346457 36418 := by decide +kernel
private theorem shard220 : cover leaf 82861562632926 splits3 41430781318947 36418 := by decide +kernel
private theorem shard221 : cover leaf 82861562632926 splits3 41430781325759 36418 := by decide +kernel
private theorem shard222 : cover leaf 82861562632926 splits3 41430781332571 36418 := by decide +kernel
private theorem shard223 : cover leaf 82861562632926 splits3 41430781346195 36418 := by decide +kernel
private theorem shard224 : cover leaf 82861562632926 splits3 41430781330213 36418 := by decide +kernel
private theorem shard225 : cover leaf 82861562632926 splits3 41430781336763 36418 := by decide +kernel
private theorem shard226 : cover leaf 82861562632926 splits3 41430781318423 36418 := by decide +kernel
private theorem shard227 : cover leaf 82861562632926 splits3 41430781322877 36418 := by decide +kernel
private theorem shard228 : cover leaf 82861562632926 splits3 41430781329689 36418 := by decide +kernel
private theorem shard229 : cover leaf 82861562632926 splits3 41430781336501 36418 := by decide +kernel
private theorem shard230 : cover leaf 82861562632926 splits3 41430781331785 36418 := by decide +kernel
private theorem shard231 : cover leaf 82861562632926 splits3 41430781322615 36418 := by decide +kernel
private theorem shard232 : cover leaf 82861562632926 splits3 41430781349863 36418 := by decide +kernel
private theorem shard233 : cover leaf 82861562632926 splits3 41430781347505 36418 := by decide +kernel
private theorem shard234 : cover leaf 82861562632926 splits3 41430781324711 36418 := by decide +kernel
private theorem shard235 : cover leaf 82861562632926 splits3 41430781338335 36418 := by decide +kernel
theorem coverFrom114Prefix8 : cover leaf 82861562632926 splits2 41430781316589 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781326807 36418 && (cover leaf 82861562632926 splits3 41430781333619 36418 && (cover leaf 82861562632926 splits3 41430781340431 36418 && (cover leaf 82861562632926 splits3 41430781317637 36418 && (cover leaf 82861562632926 splits3 41430781344885 36418 && (cover leaf 82861562632926 splits3 41430781326545 36418 && (cover leaf 82861562632926 splits3 41430781326283 36418 && (cover leaf 82861562632926 splits3 41430781346719 36418 && (cover leaf 82861562632926 splits3 41430781346457 36418 && (cover leaf 82861562632926 splits3 41430781318947 36418 && (cover leaf 82861562632926 splits3 41430781325759 36418 && (cover leaf 82861562632926 splits3 41430781332571 36418 && (cover leaf 82861562632926 splits3 41430781346195 36418 && (cover leaf 82861562632926 splits3 41430781330213 36418 && (cover leaf 82861562632926 splits3 41430781336763 36418 && (cover leaf 82861562632926 splits3 41430781318423 36418 && (cover leaf 82861562632926 splits3 41430781322877 36418 && (cover leaf 82861562632926 splits3 41430781329689 36418 && (cover leaf 82861562632926 splits3 41430781336501 36418 && (cover leaf 82861562632926 splits3 41430781331785 36418 && (cover leaf 82861562632926 splits3 41430781322615 36418 && (cover leaf 82861562632926 splits3 41430781349863 36418 && (cover leaf 82861562632926 splits3 41430781347505 36418 && (cover leaf 82861562632926 splits3 41430781324711 36418 && (cover leaf 82861562632926 splits3 41430781338335 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard211, shard212, shard213, shard214, shard215, shard216, shard217, shard218, shard219, shard220, shard221, shard222, shard223, shard224, shard225, shard226, shard227, shard228, shard229, shard230, shard231, shard232, shard233, shard234, shard235⟩
#print axioms coverFrom114Prefix8
end Sieve
