import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard185 : cover leaf 82861562632926 splits3 41430781331255 36418 := by decide +kernel
private theorem shard186 : cover leaf 82861562632926 splits3 41430781338067 36418 := by decide +kernel
private theorem shard187 : cover leaf 82861562632926 splits3 41430781344879 36418 := by decide +kernel
private theorem shard188 : cover leaf 82861562632926 splits3 41430781322085 36418 := by decide +kernel
private theorem shard189 : cover leaf 82861562632926 splits3 41430781349333 36418 := by decide +kernel
private theorem shard190 : cover leaf 82861562632926 splits3 41430781330993 36418 := by decide +kernel
private theorem shard191 : cover leaf 82861562632926 splits3 41430781330731 36418 := by decide +kernel
private theorem shard192 : cover leaf 82861562632926 splits3 41430781351167 36418 := by decide +kernel
private theorem shard193 : cover leaf 82861562632926 splits3 41430781350905 36418 := by decide +kernel
private theorem shard194 : cover leaf 82861562632926 splits3 41430781323395 36418 := by decide +kernel
private theorem shard195 : cover leaf 82861562632926 splits3 41430781330207 36418 := by decide +kernel
private theorem shard196 : cover leaf 82861562632926 splits3 41430781337019 36418 := by decide +kernel
private theorem shard197 : cover leaf 82861562632926 splits3 41430781350643 36418 := by decide +kernel
private theorem shard198 : cover leaf 82861562632926 splits3 41430781334661 36418 := by decide +kernel
private theorem shard199 : cover leaf 82861562632926 splits3 41430781341211 36418 := by decide +kernel
private theorem shard200 : cover leaf 82861562632926 splits3 41430781322871 36418 := by decide +kernel
private theorem shard201 : cover leaf 82861562632926 splits3 41430781327325 36418 := by decide +kernel
private theorem shard202 : cover leaf 82861562632926 splits3 41430781334137 36418 := by decide +kernel
private theorem shard203 : cover leaf 82861562632926 splits3 41430781340949 36418 := by decide +kernel
private theorem shard204 : cover leaf 82861562632926 splits3 41430781336233 36418 := by decide +kernel
private theorem shard205 : cover leaf 82861562632926 splits3 41430781327063 36418 := by decide +kernel
private theorem shard206 : cover leaf 82861562632926 splits3 41430781317893 36418 := by decide +kernel
private theorem shard207 : cover leaf 82861562632926 splits3 41430781351953 36418 := by decide +kernel
private theorem shard208 : cover leaf 82861562632926 splits3 41430781329159 36418 := by decide +kernel
private theorem shard209 : cover leaf 82861562632926 splits3 41430781342783 36418 := by decide +kernel
theorem coverFrom114Prefix7 : cover leaf 82861562632926 splits2 41430781316583 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781331255 36418 && (cover leaf 82861562632926 splits3 41430781338067 36418 && (cover leaf 82861562632926 splits3 41430781344879 36418 && (cover leaf 82861562632926 splits3 41430781322085 36418 && (cover leaf 82861562632926 splits3 41430781349333 36418 && (cover leaf 82861562632926 splits3 41430781330993 36418 && (cover leaf 82861562632926 splits3 41430781330731 36418 && (cover leaf 82861562632926 splits3 41430781351167 36418 && (cover leaf 82861562632926 splits3 41430781350905 36418 && (cover leaf 82861562632926 splits3 41430781323395 36418 && (cover leaf 82861562632926 splits3 41430781330207 36418 && (cover leaf 82861562632926 splits3 41430781337019 36418 && (cover leaf 82861562632926 splits3 41430781350643 36418 && (cover leaf 82861562632926 splits3 41430781334661 36418 && (cover leaf 82861562632926 splits3 41430781341211 36418 && (cover leaf 82861562632926 splits3 41430781322871 36418 && (cover leaf 82861562632926 splits3 41430781327325 36418 && (cover leaf 82861562632926 splits3 41430781334137 36418 && (cover leaf 82861562632926 splits3 41430781340949 36418 && (cover leaf 82861562632926 splits3 41430781336233 36418 && (cover leaf 82861562632926 splits3 41430781327063 36418 && (cover leaf 82861562632926 splits3 41430781317893 36418 && (cover leaf 82861562632926 splits3 41430781351953 36418 && (cover leaf 82861562632926 splits3 41430781329159 36418 && (cover leaf 82861562632926 splits3 41430781342783 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard185, shard186, shard187, shard188, shard189, shard190, shard191, shard192, shard193, shard194, shard195, shard196, shard197, shard198, shard199, shard200, shard201, shard202, shard203, shard204, shard205, shard206, shard207, shard208, shard209⟩
#print axioms coverFrom114Prefix7
end Sieve
