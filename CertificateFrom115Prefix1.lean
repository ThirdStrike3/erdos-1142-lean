import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard125 : cover leaf 165723125265851 splits4 82861562722141 254926 := by decide +kernel
private theorem shard126 : cover leaf 165723125265851 splits4 82861562685723 254926 := by decide +kernel
private theorem shard127 : cover leaf 165723125265851 splits4 82861562831395 254926 := by decide +kernel
private theorem shard128 : cover leaf 165723125265851 splits4 82861562649305 254926 := by decide +kernel
private theorem shard124 : cover leaf 165723125265851 splits3 82861562649305 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562722141 254926 && (cover leaf 165723125265851 splits4 82861562685723 254926 && (cover leaf 165723125265851 splits4 82861562831395 254926 && (cover leaf 165723125265851 splits4 82861562649305 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard125, shard126, shard127, shard128⟩
private theorem shard130 : cover leaf 165723125265851 splits4 82861562656117 254926 := by decide +kernel
private theorem shard131 : cover leaf 165723125265851 splits4 82861562874625 254926 := by decide +kernel
private theorem shard132 : cover leaf 165723125265851 splits4 82861562765371 254926 := by decide +kernel
private theorem shard133 : cover leaf 165723125265851 splits4 82861562838207 254926 := by decide +kernel
private theorem shard129 : cover leaf 165723125265851 splits3 82861562656117 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562656117 254926 && (cover leaf 165723125265851 splits4 82861562874625 254926 && (cover leaf 165723125265851 splits4 82861562765371 254926 && (cover leaf 165723125265851 splits4 82861562838207 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard130, shard131, shard132, shard133⟩
private theorem shard135 : cover leaf 165723125265851 splits4 82861562845019 254926 := by decide +kernel
private theorem shard136 : cover leaf 165723125265851 splits4 82861562808601 254926 := by decide +kernel
private theorem shard137 : cover leaf 165723125265851 splits4 82861562699347 254926 := by decide +kernel
private theorem shard138 : cover leaf 165723125265851 splits4 82861562772183 254926 := by decide +kernel
private theorem shard134 : cover leaf 165723125265851 splits3 82861562662929 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562845019 254926 && (cover leaf 165723125265851 splits4 82861562808601 254926 && (cover leaf 165723125265851 splits4 82861562699347 254926 && (cover leaf 165723125265851 splits4 82861562772183 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard135, shard136, shard137, shard138⟩
private theorem shard140 : cover leaf 165723125265851 splits4 82861562712971 254926 := by decide +kernel
private theorem shard141 : cover leaf 165723125265851 splits4 82861562676553 254926 := by decide +kernel
private theorem shard142 : cover leaf 165723125265851 splits4 82861562822225 254926 := by decide +kernel
private theorem shard143 : cover leaf 165723125265851 splits4 82861562640135 254926 := by decide +kernel
private theorem shard139 : cover leaf 165723125265851 splits3 82861562640135 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562712971 254926 && (cover leaf 165723125265851 splits4 82861562676553 254926 && (cover leaf 165723125265851 splits4 82861562822225 254926 && (cover leaf 165723125265851 splits4 82861562640135 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard140, shard141, shard142, shard143⟩
private theorem shard145 : cover leaf 165723125265851 splits4 82861562703801 254926 := by decide +kernel
private theorem shard146 : cover leaf 165723125265851 splits4 82861562667383 254926 := by decide +kernel
private theorem shard147 : cover leaf 165723125265851 splits4 82861562813055 254926 := by decide +kernel
private theorem shard148 : cover leaf 165723125265851 splits4 82861562885891 254926 := by decide +kernel
private theorem shard144 : cover leaf 165723125265851 splits3 82861562667383 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562703801 254926 && (cover leaf 165723125265851 splits4 82861562667383 254926 && (cover leaf 165723125265851 splits4 82861562813055 254926 && (cover leaf 165723125265851 splits4 82861562885891 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard145, shard146, shard147, shard148⟩
private theorem shard150 : cover leaf 165723125265851 splits4 82861562685461 254926 := by decide +kernel
private theorem shard151 : cover leaf 165723125265851 splits4 82861562649043 254926 := by decide +kernel
private theorem shard152 : cover leaf 165723125265851 splits4 82861562794715 254926 := by decide +kernel
private theorem shard153 : cover leaf 165723125265851 splits4 82861562867551 254926 := by decide +kernel
private theorem shard149 : cover leaf 165723125265851 splits3 82861562649043 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562685461 254926 && (cover leaf 165723125265851 splits4 82861562649043 254926 && (cover leaf 165723125265851 splits4 82861562794715 254926 && (cover leaf 165723125265851 splits4 82861562867551 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard150, shard151, shard152, shard153⟩
private theorem shard155 : cover leaf 165723125265851 splits4 82861562648781 254926 := by decide +kernel
private theorem shard156 : cover leaf 165723125265851 splits4 82861562867289 254926 := by decide +kernel
private theorem shard157 : cover leaf 165723125265851 splits4 82861562758035 254926 := by decide +kernel
private theorem shard158 : cover leaf 165723125265851 splits4 82861562830871 254926 := by decide +kernel
private theorem shard154 : cover leaf 165723125265851 splits3 82861562648781 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562648781 254926 && (cover leaf 165723125265851 splits4 82861562867289 254926 && (cover leaf 165723125265851 splits4 82861562758035 254926 && (cover leaf 165723125265851 splits4 82861562830871 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard155, shard156, shard157, shard158⟩
private theorem shard160 : cover leaf 165723125265851 splits4 82861562705635 254926 := by decide +kernel
private theorem shard161 : cover leaf 165723125265851 splits4 82861562669217 254926 := by decide +kernel
private theorem shard162 : cover leaf 165723125265851 splits4 82861562814889 254926 := by decide +kernel
private theorem shard163 : cover leaf 165723125265851 splits4 82861562887725 254926 := by decide +kernel
private theorem shard159 : cover leaf 165723125265851 splits3 82861562669217 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562705635 254926 && (cover leaf 165723125265851 splits4 82861562669217 254926 && (cover leaf 165723125265851 splits4 82861562814889 254926 && (cover leaf 165723125265851 splits4 82861562887725 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard160, shard161, shard162, shard163⟩
private theorem shard165 : cover leaf 165723125265851 splits4 82861562668955 254926 := by decide +kernel
private theorem shard166 : cover leaf 165723125265851 splits4 82861562887463 254926 := by decide +kernel
private theorem shard167 : cover leaf 165723125265851 splits4 82861562778209 254926 := by decide +kernel
private theorem shard168 : cover leaf 165723125265851 splits4 82861562851045 254926 := by decide +kernel
private theorem shard164 : cover leaf 165723125265851 splits3 82861562668955 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562668955 254926 && (cover leaf 165723125265851 splits4 82861562887463 254926 && (cover leaf 165723125265851 splits4 82861562778209 254926 && (cover leaf 165723125265851 splits4 82861562851045 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard165, shard166, shard167, shard168⟩
private theorem shard170 : cover leaf 165723125265851 splits4 82861562641445 254926 := by decide +kernel
private theorem shard171 : cover leaf 165723125265851 splits4 82861562859953 254926 := by decide +kernel
private theorem shard172 : cover leaf 165723125265851 splits4 82861562750699 254926 := by decide +kernel
private theorem shard173 : cover leaf 165723125265851 splits4 82861562823535 254926 := by decide +kernel
private theorem shard169 : cover leaf 165723125265851 splits3 82861562641445 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562641445 254926 && (cover leaf 165723125265851 splits4 82861562859953 254926 && (cover leaf 165723125265851 splits4 82861562750699 254926 && (cover leaf 165723125265851 splits4 82861562823535 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard170, shard171, shard172, shard173⟩
private theorem shard175 : cover leaf 165723125265851 splits4 82861562830347 254926 := by decide +kernel
private theorem shard176 : cover leaf 165723125265851 splits4 82861562793929 254926 := by decide +kernel
private theorem shard177 : cover leaf 165723125265851 splits4 82861562684675 254926 := by decide +kernel
private theorem shard178 : cover leaf 165723125265851 splits4 82861562757511 254926 := by decide +kernel
private theorem shard174 : cover leaf 165723125265851 splits3 82861562648257 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562830347 254926 && (cover leaf 165723125265851 splits4 82861562793929 254926 && (cover leaf 165723125265851 splits4 82861562684675 254926 && (cover leaf 165723125265851 splits4 82861562757511 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard175, shard176, shard177, shard178⟩
private theorem shard180 : cover leaf 165723125265851 splits4 82861562764323 254926 := by decide +kernel
private theorem shard181 : cover leaf 165723125265851 splits4 82861562727905 254926 := by decide +kernel
private theorem shard182 : cover leaf 165723125265851 splits4 82861562873577 254926 := by decide +kernel
private theorem shard183 : cover leaf 165723125265851 splits4 82861562691487 254926 := by decide +kernel
private theorem shard179 : cover leaf 165723125265851 splits3 82861562655069 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562764323 254926 && (cover leaf 165723125265851 splits4 82861562727905 254926 && (cover leaf 165723125265851 splits4 82861562873577 254926 && (cover leaf 165723125265851 splits4 82861562691487 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard180, shard181, shard182, shard183⟩
private theorem shard185 : cover leaf 165723125265851 splits4 82861562887201 254926 := by decide +kernel
private theorem shard186 : cover leaf 165723125265851 splits4 82861562850783 254926 := by decide +kernel
private theorem shard187 : cover leaf 165723125265851 splits4 82861562741529 254926 := by decide +kernel
private theorem shard188 : cover leaf 165723125265851 splits4 82861562814365 254926 := by decide +kernel
private theorem shard184 : cover leaf 165723125265851 splits3 82861562668693 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562887201 254926 && (cover leaf 165723125265851 splits4 82861562850783 254926 && (cover leaf 165723125265851 splits4 82861562741529 254926 && (cover leaf 165723125265851 splits4 82861562814365 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard185, shard186, shard187, shard188⟩
private theorem shard190 : cover leaf 165723125265851 splits4 82861562689129 254926 := by decide +kernel
private theorem shard191 : cover leaf 165723125265851 splits4 82861562652711 254926 := by decide +kernel
private theorem shard192 : cover leaf 165723125265851 splits4 82861562798383 254926 := by decide +kernel
private theorem shard193 : cover leaf 165723125265851 splits4 82861562871219 254926 := by decide +kernel
private theorem shard189 : cover leaf 165723125265851 splits3 82861562652711 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562689129 254926 && (cover leaf 165723125265851 splits4 82861562652711 254926 && (cover leaf 165723125265851 splits4 82861562798383 254926 && (cover leaf 165723125265851 splits4 82861562871219 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard190, shard191, shard192, shard193⟩
private theorem shard195 : cover leaf 165723125265851 splits4 82861562841351 254926 := by decide +kernel
private theorem shard196 : cover leaf 165723125265851 splits4 82861562804933 254926 := by decide +kernel
private theorem shard197 : cover leaf 165723125265851 splits4 82861562695679 254926 := by decide +kernel
private theorem shard198 : cover leaf 165723125265851 splits4 82861562768515 254926 := by decide +kernel
private theorem shard194 : cover leaf 165723125265851 splits3 82861562659261 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562841351 254926 && (cover leaf 165723125265851 splits4 82861562804933 254926 && (cover leaf 165723125265851 splits4 82861562695679 254926 && (cover leaf 165723125265851 splits4 82861562768515 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard195, shard196, shard197, shard198⟩
private theorem shard200 : cover leaf 165723125265851 splits4 82861562823011 254926 := by decide +kernel
private theorem shard201 : cover leaf 165723125265851 splits4 82861562786593 254926 := by decide +kernel
private theorem shard202 : cover leaf 165723125265851 splits4 82861562677339 254926 := by decide +kernel
private theorem shard203 : cover leaf 165723125265851 splits4 82861562750175 254926 := by decide +kernel
private theorem shard199 : cover leaf 165723125265851 splits3 82861562640921 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562823011 254926 && (cover leaf 165723125265851 splits4 82861562786593 254926 && (cover leaf 165723125265851 splits4 82861562677339 254926 && (cover leaf 165723125265851 splits4 82861562750175 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard200, shard201, shard202, shard203⟩
private theorem shard205 : cover leaf 165723125265851 splits4 82861562870695 254926 := by decide +kernel
private theorem shard206 : cover leaf 165723125265851 splits4 82861562834277 254926 := by decide +kernel
private theorem shard207 : cover leaf 165723125265851 splits4 82861562725023 254926 := by decide +kernel
private theorem shard208 : cover leaf 165723125265851 splits4 82861562797859 254926 := by decide +kernel
private theorem shard204 : cover leaf 165723125265851 splits3 82861562652187 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562870695 254926 && (cover leaf 165723125265851 splits4 82861562834277 254926 && (cover leaf 165723125265851 splits4 82861562725023 254926 && (cover leaf 165723125265851 splits4 82861562797859 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard205, shard206, shard207, shard208⟩
private theorem shard210 : cover leaf 165723125265851 splits4 82861562804671 254926 := by decide +kernel
private theorem shard211 : cover leaf 165723125265851 splits4 82861562768253 254926 := by decide +kernel
private theorem shard212 : cover leaf 165723125265851 splits4 82861562658999 254926 := by decide +kernel
private theorem shard213 : cover leaf 165723125265851 splits4 82861562731835 254926 := by decide +kernel
private theorem shard209 : cover leaf 165723125265851 splits3 82861562658999 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562804671 254926 && (cover leaf 165723125265851 splits4 82861562768253 254926 && (cover leaf 165723125265851 splits4 82861562658999 254926 && (cover leaf 165723125265851 splits4 82861562731835 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard210, shard211, shard212, shard213⟩
private theorem shard215 : cover leaf 165723125265851 splits4 82861562654283 254926 := by decide +kernel
private theorem shard216 : cover leaf 165723125265851 splits4 82861562872791 254926 := by decide +kernel
private theorem shard217 : cover leaf 165723125265851 splits4 82861562763537 254926 := by decide +kernel
private theorem shard218 : cover leaf 165723125265851 splits4 82861562836373 254926 := by decide +kernel
private theorem shard214 : cover leaf 165723125265851 splits3 82861562654283 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562654283 254926 && (cover leaf 165723125265851 splits4 82861562872791 254926 && (cover leaf 165723125265851 splits4 82861562763537 254926 && (cover leaf 165723125265851 splits4 82861562836373 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard215, shard216, shard217, shard218⟩
private theorem shard220 : cover leaf 165723125265851 splits4 82861562645113 254926 := by decide +kernel
private theorem shard221 : cover leaf 165723125265851 splits4 82861562863621 254926 := by decide +kernel
private theorem shard222 : cover leaf 165723125265851 splits4 82861562754367 254926 := by decide +kernel
private theorem shard223 : cover leaf 165723125265851 splits4 82861562827203 254926 := by decide +kernel
private theorem shard219 : cover leaf 165723125265851 splits3 82861562645113 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562645113 254926 && (cover leaf 165723125265851 splits4 82861562863621 254926 && (cover leaf 165723125265851 splits4 82861562754367 254926 && (cover leaf 165723125265851 splits4 82861562827203 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard220, shard221, shard222, shard223⟩
private theorem shard225 : cover leaf 165723125265851 splits4 82861562635943 254926 := by decide +kernel
private theorem shard226 : cover leaf 165723125265851 splits4 82861562854451 254926 := by decide +kernel
private theorem shard227 : cover leaf 165723125265851 splits4 82861562745197 254926 := by decide +kernel
private theorem shard228 : cover leaf 165723125265851 splits4 82861562818033 254926 := by decide +kernel
private theorem shard224 : cover leaf 165723125265851 splits3 82861562635943 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562635943 254926 && (cover leaf 165723125265851 splits4 82861562854451 254926 && (cover leaf 165723125265851 splits4 82861562745197 254926 && (cover leaf 165723125265851 splits4 82861562818033 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard225, shard226, shard227, shard228⟩
private theorem shard230 : cover leaf 165723125265851 splits4 82861562815675 254926 := by decide +kernel
private theorem shard231 : cover leaf 165723125265851 splits4 82861562779257 254926 := by decide +kernel
private theorem shard232 : cover leaf 165723125265851 splits4 82861562670003 254926 := by decide +kernel
private theorem shard233 : cover leaf 165723125265851 splits4 82861562742839 254926 := by decide +kernel
private theorem shard229 : cover leaf 165723125265851 splits3 82861562633585 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562815675 254926 && (cover leaf 165723125265851 splits4 82861562779257 254926 && (cover leaf 165723125265851 splits4 82861562670003 254926 && (cover leaf 165723125265851 splits4 82861562742839 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard230, shard231, shard232, shard233⟩
private theorem shard235 : cover leaf 165723125265851 splits4 82861562683627 254926 := by decide +kernel
private theorem shard236 : cover leaf 165723125265851 splits4 82861562647209 254926 := by decide +kernel
private theorem shard237 : cover leaf 165723125265851 splits4 82861562792881 254926 := by decide +kernel
private theorem shard238 : cover leaf 165723125265851 splits4 82861562865717 254926 := by decide +kernel
private theorem shard234 : cover leaf 165723125265851 splits3 82861562647209 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562683627 254926 && (cover leaf 165723125265851 splits4 82861562647209 254926 && (cover leaf 165723125265851 splits4 82861562792881 254926 && (cover leaf 165723125265851 splits4 82861562865717 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard235, shard236, shard237, shard238⟩
private theorem shard240 : cover leaf 165723125265851 splits4 82861562806505 254926 := by decide +kernel
private theorem shard241 : cover leaf 165723125265851 splits4 82861562770087 254926 := by decide +kernel
private theorem shard242 : cover leaf 165723125265851 splits4 82861562660833 254926 := by decide +kernel
private theorem shard243 : cover leaf 165723125265851 splits4 82861562733669 254926 := by decide +kernel
private theorem shard239 : cover leaf 165723125265851 splits3 82861562660833 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562806505 254926 && (cover leaf 165723125265851 splits4 82861562770087 254926 && (cover leaf 165723125265851 splits4 82861562660833 254926 && (cover leaf 165723125265851 splits4 82861562733669 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard240, shard241, shard242, shard243⟩
theorem coverFrom115Prefix1 : cover leaf 165723125265851 splits2 82861562633061 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562649305 36418 && (cover leaf 165723125265851 splits3 82861562656117 36418 && (cover leaf 165723125265851 splits3 82861562662929 36418 && (cover leaf 165723125265851 splits3 82861562640135 36418 && (cover leaf 165723125265851 splits3 82861562667383 36418 && (cover leaf 165723125265851 splits3 82861562649043 36418 && (cover leaf 165723125265851 splits3 82861562648781 36418 && (cover leaf 165723125265851 splits3 82861562669217 36418 && (cover leaf 165723125265851 splits3 82861562668955 36418 && (cover leaf 165723125265851 splits3 82861562641445 36418 && (cover leaf 165723125265851 splits3 82861562648257 36418 && (cover leaf 165723125265851 splits3 82861562655069 36418 && (cover leaf 165723125265851 splits3 82861562668693 36418 && (cover leaf 165723125265851 splits3 82861562652711 36418 && (cover leaf 165723125265851 splits3 82861562659261 36418 && (cover leaf 165723125265851 splits3 82861562640921 36418 && (cover leaf 165723125265851 splits3 82861562652187 36418 && (cover leaf 165723125265851 splits3 82861562658999 36418 && (cover leaf 165723125265851 splits3 82861562654283 36418 && (cover leaf 165723125265851 splits3 82861562645113 36418 && (cover leaf 165723125265851 splits3 82861562635943 36418 && (cover leaf 165723125265851 splits3 82861562633585 36418 && (cover leaf 165723125265851 splits3 82861562647209 36418 && (cover leaf 165723125265851 splits3 82861562660833 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard124, shard129, shard134, shard139, shard144, shard149, shard154, shard159, shard164, shard169, shard174, shard179, shard184, shard189, shard194, shard199, shard204, shard209, shard214, shard219, shard224, shard229, shard234, shard239⟩
#print axioms coverFrom115Prefix1
end Sieve
