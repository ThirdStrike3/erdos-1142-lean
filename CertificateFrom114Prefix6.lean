import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard159 : cover leaf 82861562632926 splits3 41430781337927 36418 := by decide +kernel
private theorem shard160 : cover leaf 82861562632926 splits3 41430781344739 36418 := by decide +kernel
private theorem shard161 : cover leaf 82861562632926 splits3 41430781351551 36418 := by decide +kernel
private theorem shard162 : cover leaf 82861562632926 splits3 41430781328757 36418 := by decide +kernel
private theorem shard163 : cover leaf 82861562632926 splits3 41430781319587 36418 := by decide +kernel
private theorem shard164 : cover leaf 82861562632926 splits3 41430781337665 36418 := by decide +kernel
private theorem shard165 : cover leaf 82861562632926 splits3 41430781337403 36418 := by decide +kernel
private theorem shard166 : cover leaf 82861562632926 splits3 41430781321421 36418 := by decide +kernel
private theorem shard167 : cover leaf 82861562632926 splits3 41430781321159 36418 := by decide +kernel
private theorem shard168 : cover leaf 82861562632926 splits3 41430781330067 36418 := by decide +kernel
private theorem shard169 : cover leaf 82861562632926 splits3 41430781336879 36418 := by decide +kernel
private theorem shard170 : cover leaf 82861562632926 splits3 41430781343691 36418 := by decide +kernel
private theorem shard171 : cover leaf 82861562632926 splits3 41430781320897 36418 := by decide +kernel
private theorem shard172 : cover leaf 82861562632926 splits3 41430781341333 36418 := by decide +kernel
private theorem shard173 : cover leaf 82861562632926 splits3 41430781347883 36418 := by decide +kernel
private theorem shard174 : cover leaf 82861562632926 splits3 41430781329543 36418 := by decide +kernel
private theorem shard175 : cover leaf 82861562632926 splits3 41430781333997 36418 := by decide +kernel
private theorem shard176 : cover leaf 82861562632926 splits3 41430781340809 36418 := by decide +kernel
private theorem shard177 : cover leaf 82861562632926 splits3 41430781347621 36418 := by decide +kernel
private theorem shard178 : cover leaf 82861562632926 splits3 41430781342905 36418 := by decide +kernel
private theorem shard179 : cover leaf 82861562632926 splits3 41430781333735 36418 := by decide +kernel
private theorem shard180 : cover leaf 82861562632926 splits3 41430781324565 36418 := by decide +kernel
private theorem shard181 : cover leaf 82861562632926 splits3 41430781322207 36418 := by decide +kernel
private theorem shard182 : cover leaf 82861562632926 splits3 41430781335831 36418 := by decide +kernel
private theorem shard183 : cover leaf 82861562632926 splits3 41430781349455 36418 := by decide +kernel
theorem coverFrom114Prefix6 : cover leaf 82861562632926 splits2 41430781316705 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781337927 36418 && (cover leaf 82861562632926 splits3 41430781344739 36418 && (cover leaf 82861562632926 splits3 41430781351551 36418 && (cover leaf 82861562632926 splits3 41430781328757 36418 && (cover leaf 82861562632926 splits3 41430781319587 36418 && (cover leaf 82861562632926 splits3 41430781337665 36418 && (cover leaf 82861562632926 splits3 41430781337403 36418 && (cover leaf 82861562632926 splits3 41430781321421 36418 && (cover leaf 82861562632926 splits3 41430781321159 36418 && (cover leaf 82861562632926 splits3 41430781330067 36418 && (cover leaf 82861562632926 splits3 41430781336879 36418 && (cover leaf 82861562632926 splits3 41430781343691 36418 && (cover leaf 82861562632926 splits3 41430781320897 36418 && (cover leaf 82861562632926 splits3 41430781341333 36418 && (cover leaf 82861562632926 splits3 41430781347883 36418 && (cover leaf 82861562632926 splits3 41430781329543 36418 && (cover leaf 82861562632926 splits3 41430781333997 36418 && (cover leaf 82861562632926 splits3 41430781340809 36418 && (cover leaf 82861562632926 splits3 41430781347621 36418 && (cover leaf 82861562632926 splits3 41430781342905 36418 && (cover leaf 82861562632926 splits3 41430781333735 36418 && (cover leaf 82861562632926 splits3 41430781324565 36418 && (cover leaf 82861562632926 splits3 41430781322207 36418 && (cover leaf 82861562632926 splits3 41430781335831 36418 && (cover leaf 82861562632926 splits3 41430781349455 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard159, shard160, shard161, shard162, shard163, shard164, shard165, shard166, shard167, shard168, shard169, shard170, shard171, shard172, shard173, shard174, shard175, shard176, shard177, shard178, shard179, shard180, shard181, shard182, shard183⟩
#print axioms coverFrom114Prefix6
end Sieve
