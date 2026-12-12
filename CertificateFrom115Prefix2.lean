import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard246 : cover leaf 165723125265851 splits4 82861562747439 254926 := by decide +kernel
private theorem shard247 : cover leaf 165723125265851 splits4 82861562711021 254926 := by decide +kernel
private theorem shard248 : cover leaf 165723125265851 splits4 82861562856693 254926 := by decide +kernel
private theorem shard249 : cover leaf 165723125265851 splits4 82861562674603 254926 := by decide +kernel
private theorem shard245 : cover leaf 165723125265851 splits3 82861562638185 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562747439 254926 && (cover leaf 165723125265851 splits4 82861562711021 254926 && (cover leaf 165723125265851 splits4 82861562856693 254926 && (cover leaf 165723125265851 splits4 82861562674603 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard246, shard247, shard248, shard249⟩
private theorem shard251 : cover leaf 165723125265851 splits4 82861562681415 254926 := by decide +kernel
private theorem shard252 : cover leaf 165723125265851 splits4 82861562644997 254926 := by decide +kernel
private theorem shard253 : cover leaf 165723125265851 splits4 82861562790669 254926 := by decide +kernel
private theorem shard254 : cover leaf 165723125265851 splits4 82861562863505 254926 := by decide +kernel
private theorem shard250 : cover leaf 165723125265851 splits3 82861562644997 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562681415 254926 && (cover leaf 165723125265851 splits4 82861562644997 254926 && (cover leaf 165723125265851 splits4 82861562790669 254926 && (cover leaf 165723125265851 splits4 82861562863505 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard251, shard252, shard253, shard254⟩
private theorem shard256 : cover leaf 165723125265851 splits4 82861562870317 254926 := by decide +kernel
private theorem shard257 : cover leaf 165723125265851 splits4 82861562833899 254926 := by decide +kernel
private theorem shard258 : cover leaf 165723125265851 splits4 82861562724645 254926 := by decide +kernel
private theorem shard259 : cover leaf 165723125265851 splits4 82861562797481 254926 := by decide +kernel
private theorem shard255 : cover leaf 165723125265851 splits3 82861562651809 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562870317 254926 && (cover leaf 165723125265851 splits4 82861562833899 254926 && (cover leaf 165723125265851 splits4 82861562724645 254926 && (cover leaf 165723125265851 splits4 82861562797481 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard256, shard257, shard258, shard259⟩
private theorem shard261 : cover leaf 165723125265851 splits4 82861562738269 254926 := by decide +kernel
private theorem shard262 : cover leaf 165723125265851 splits4 82861562701851 254926 := by decide +kernel
private theorem shard263 : cover leaf 165723125265851 splits4 82861562847523 254926 := by decide +kernel
private theorem shard264 : cover leaf 165723125265851 splits4 82861562665433 254926 := by decide +kernel
private theorem shard260 : cover leaf 165723125265851 splits3 82861562665433 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562738269 254926 && (cover leaf 165723125265851 splits4 82861562701851 254926 && (cover leaf 165723125265851 splits4 82861562847523 254926 && (cover leaf 165723125265851 splits4 82861562665433 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard261, shard262, shard263, shard264⟩
private theorem shard266 : cover leaf 165723125265851 splits4 82861562729099 254926 := by decide +kernel
private theorem shard267 : cover leaf 165723125265851 splits4 82861562692681 254926 := by decide +kernel
private theorem shard268 : cover leaf 165723125265851 splits4 82861562838353 254926 := by decide +kernel
private theorem shard269 : cover leaf 165723125265851 splits4 82861562656263 254926 := by decide +kernel
private theorem shard265 : cover leaf 165723125265851 splits3 82861562656263 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562729099 254926 && (cover leaf 165723125265851 splits4 82861562692681 254926 && (cover leaf 165723125265851 splits4 82861562838353 254926 && (cover leaf 165723125265851 splits4 82861562656263 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard266, shard267, shard268, shard269⟩
private theorem shard271 : cover leaf 165723125265851 splits4 82861562710759 254926 := by decide +kernel
private theorem shard272 : cover leaf 165723125265851 splits4 82861562674341 254926 := by decide +kernel
private theorem shard273 : cover leaf 165723125265851 splits4 82861562820013 254926 := by decide +kernel
private theorem shard274 : cover leaf 165723125265851 splits4 82861562637923 254926 := by decide +kernel
private theorem shard270 : cover leaf 165723125265851 splits3 82861562637923 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562710759 254926 && (cover leaf 165723125265851 splits4 82861562674341 254926 && (cover leaf 165723125265851 splits4 82861562820013 254926 && (cover leaf 165723125265851 splits4 82861562637923 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard271, shard272, shard273, shard274⟩
private theorem shard276 : cover leaf 165723125265851 splits4 82861562674079 254926 := by decide +kernel
private theorem shard277 : cover leaf 165723125265851 splits4 82861562637661 254926 := by decide +kernel
private theorem shard278 : cover leaf 165723125265851 splits4 82861562783333 254926 := by decide +kernel
private theorem shard279 : cover leaf 165723125265851 splits4 82861562856169 254926 := by decide +kernel
private theorem shard275 : cover leaf 165723125265851 splits3 82861562637661 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562674079 254926 && (cover leaf 165723125265851 splits4 82861562637661 254926 && (cover leaf 165723125265851 splits4 82861562783333 254926 && (cover leaf 165723125265851 splits4 82861562856169 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard276, shard277, shard278, shard279⟩
private theorem shard281 : cover leaf 165723125265851 splits4 82861562730933 254926 := by decide +kernel
private theorem shard282 : cover leaf 165723125265851 splits4 82861562694515 254926 := by decide +kernel
private theorem shard283 : cover leaf 165723125265851 splits4 82861562840187 254926 := by decide +kernel
private theorem shard284 : cover leaf 165723125265851 splits4 82861562658097 254926 := by decide +kernel
private theorem shard280 : cover leaf 165723125265851 splits3 82861562658097 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562730933 254926 && (cover leaf 165723125265851 splits4 82861562694515 254926 && (cover leaf 165723125265851 splits4 82861562840187 254926 && (cover leaf 165723125265851 splits4 82861562658097 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard281, shard282, shard283, shard284⟩
private theorem shard286 : cover leaf 165723125265851 splits4 82861562694253 254926 := by decide +kernel
private theorem shard287 : cover leaf 165723125265851 splits4 82861562657835 254926 := by decide +kernel
private theorem shard288 : cover leaf 165723125265851 splits4 82861562803507 254926 := by decide +kernel
private theorem shard289 : cover leaf 165723125265851 splits4 82861562876343 254926 := by decide +kernel
private theorem shard285 : cover leaf 165723125265851 splits3 82861562657835 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562694253 254926 && (cover leaf 165723125265851 splits4 82861562657835 254926 && (cover leaf 165723125265851 splits4 82861562803507 254926 && (cover leaf 165723125265851 splits4 82861562876343 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard286, shard287, shard288, shard289⟩
private theorem shard291 : cover leaf 165723125265851 splits4 82861562666743 254926 := by decide +kernel
private theorem shard292 : cover leaf 165723125265851 splits4 82861562885251 254926 := by decide +kernel
private theorem shard293 : cover leaf 165723125265851 splits4 82861562775997 254926 := by decide +kernel
private theorem shard294 : cover leaf 165723125265851 splits4 82861562848833 254926 := by decide +kernel
private theorem shard290 : cover leaf 165723125265851 splits3 82861562666743 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562666743 254926 && (cover leaf 165723125265851 splits4 82861562885251 254926 && (cover leaf 165723125265851 splits4 82861562775997 254926 && (cover leaf 165723125265851 splits4 82861562848833 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard291, shard292, shard293, shard294⟩
private theorem shard296 : cover leaf 165723125265851 splits4 82861562855645 254926 := by decide +kernel
private theorem shard297 : cover leaf 165723125265851 splits4 82861562819227 254926 := by decide +kernel
private theorem shard298 : cover leaf 165723125265851 splits4 82861562709973 254926 := by decide +kernel
private theorem shard299 : cover leaf 165723125265851 splits4 82861562782809 254926 := by decide +kernel
private theorem shard295 : cover leaf 165723125265851 splits3 82861562637137 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562855645 254926 && (cover leaf 165723125265851 splits4 82861562819227 254926 && (cover leaf 165723125265851 splits4 82861562709973 254926 && (cover leaf 165723125265851 splits4 82861562782809 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard296, shard297, shard298, shard299⟩
private theorem shard301 : cover leaf 165723125265851 splits4 82861562789621 254926 := by decide +kernel
private theorem shard302 : cover leaf 165723125265851 splits4 82861562753203 254926 := by decide +kernel
private theorem shard303 : cover leaf 165723125265851 splits4 82861562643949 254926 := by decide +kernel
private theorem shard304 : cover leaf 165723125265851 splits4 82861562716785 254926 := by decide +kernel
private theorem shard300 : cover leaf 165723125265851 splits3 82861562643949 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562789621 254926 && (cover leaf 165723125265851 splits4 82861562753203 254926 && (cover leaf 165723125265851 splits4 82861562643949 254926 && (cover leaf 165723125265851 splits4 82861562716785 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard301, shard302, shard303, shard304⟩
private theorem shard306 : cover leaf 165723125265851 splits4 82861562657573 254926 := by decide +kernel
private theorem shard307 : cover leaf 165723125265851 splits4 82861562876081 254926 := by decide +kernel
private theorem shard308 : cover leaf 165723125265851 splits4 82861562766827 254926 := by decide +kernel
private theorem shard309 : cover leaf 165723125265851 splits4 82861562839663 254926 := by decide +kernel
private theorem shard305 : cover leaf 165723125265851 splits3 82861562657573 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562657573 254926 && (cover leaf 165723125265851 splits4 82861562876081 254926 && (cover leaf 165723125265851 splits4 82861562766827 254926 && (cover leaf 165723125265851 splits4 82861562839663 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard306, shard307, shard308, shard309⟩
private theorem shard311 : cover leaf 165723125265851 splits4 82861562714427 254926 := by decide +kernel
private theorem shard312 : cover leaf 165723125265851 splits4 82861562678009 254926 := by decide +kernel
private theorem shard313 : cover leaf 165723125265851 splits4 82861562823681 254926 := by decide +kernel
private theorem shard314 : cover leaf 165723125265851 splits4 82861562641591 254926 := by decide +kernel
private theorem shard310 : cover leaf 165723125265851 splits3 82861562641591 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562714427 254926 && (cover leaf 165723125265851 splits4 82861562678009 254926 && (cover leaf 165723125265851 splits4 82861562823681 254926 && (cover leaf 165723125265851 splits4 82861562641591 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard311, shard312, shard313, shard314⟩
private theorem shard316 : cover leaf 165723125265851 splits4 82861562866649 254926 := by decide +kernel
private theorem shard317 : cover leaf 165723125265851 splits4 82861562830231 254926 := by decide +kernel
private theorem shard318 : cover leaf 165723125265851 splits4 82861562720977 254926 := by decide +kernel
private theorem shard319 : cover leaf 165723125265851 splits4 82861562793813 254926 := by decide +kernel
private theorem shard315 : cover leaf 165723125265851 splits3 82861562648141 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562866649 254926 && (cover leaf 165723125265851 splits4 82861562830231 254926 && (cover leaf 165723125265851 splits4 82861562720977 254926 && (cover leaf 165723125265851 splits4 82861562793813 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard316, shard317, shard318, shard319⟩
private theorem shard321 : cover leaf 165723125265851 splits4 82861562848309 254926 := by decide +kernel
private theorem shard322 : cover leaf 165723125265851 splits4 82861562811891 254926 := by decide +kernel
private theorem shard323 : cover leaf 165723125265851 splits4 82861562702637 254926 := by decide +kernel
private theorem shard324 : cover leaf 165723125265851 splits4 82861562775473 254926 := by decide +kernel
private theorem shard320 : cover leaf 165723125265851 splits3 82861562666219 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562848309 254926 && (cover leaf 165723125265851 splits4 82861562811891 254926 && (cover leaf 165723125265851 splits4 82861562702637 254926 && (cover leaf 165723125265851 splits4 82861562775473 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard321, shard322, shard323, shard324⟩
private theorem shard326 : cover leaf 165723125265851 splits4 82861562641067 254926 := by decide +kernel
private theorem shard327 : cover leaf 165723125265851 splits4 82861562859575 254926 := by decide +kernel
private theorem shard328 : cover leaf 165723125265851 splits4 82861562750321 254926 := by decide +kernel
private theorem shard329 : cover leaf 165723125265851 splits4 82861562823157 254926 := by decide +kernel
private theorem shard325 : cover leaf 165723125265851 splits3 82861562641067 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562641067 254926 && (cover leaf 165723125265851 splits4 82861562859575 254926 && (cover leaf 165723125265851 splits4 82861562750321 254926 && (cover leaf 165723125265851 splits4 82861562823157 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard326, shard327, shard328, shard329⟩
private theorem shard331 : cover leaf 165723125265851 splits4 82861562829969 254926 := by decide +kernel
private theorem shard332 : cover leaf 165723125265851 splits4 82861562793551 254926 := by decide +kernel
private theorem shard333 : cover leaf 165723125265851 splits4 82861562684297 254926 := by decide +kernel
private theorem shard334 : cover leaf 165723125265851 splits4 82861562757133 254926 := by decide +kernel
private theorem shard330 : cover leaf 165723125265851 splits3 82861562647879 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562829969 254926 && (cover leaf 165723125265851 splits4 82861562793551 254926 && (cover leaf 165723125265851 splits4 82861562684297 254926 && (cover leaf 165723125265851 splits4 82861562757133 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard331, shard332, shard333, shard334⟩
private theorem shard336 : cover leaf 165723125265851 splits4 82861562679581 254926 := by decide +kernel
private theorem shard337 : cover leaf 165723125265851 splits4 82861562643163 254926 := by decide +kernel
private theorem shard338 : cover leaf 165723125265851 splits4 82861562788835 254926 := by decide +kernel
private theorem shard339 : cover leaf 165723125265851 splits4 82861562861671 254926 := by decide +kernel
private theorem shard335 : cover leaf 165723125265851 splits3 82861562643163 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562679581 254926 && (cover leaf 165723125265851 splits4 82861562643163 254926 && (cover leaf 165723125265851 splits4 82861562788835 254926 && (cover leaf 165723125265851 splits4 82861562861671 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard336, shard337, shard338, shard339⟩
private theorem shard341 : cover leaf 165723125265851 splits4 82861562670411 254926 := by decide +kernel
private theorem shard342 : cover leaf 165723125265851 splits4 82861562633993 254926 := by decide +kernel
private theorem shard343 : cover leaf 165723125265851 splits4 82861562779665 254926 := by decide +kernel
private theorem shard344 : cover leaf 165723125265851 splits4 82861562852501 254926 := by decide +kernel
private theorem shard340 : cover leaf 165723125265851 splits3 82861562633993 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562670411 254926 && (cover leaf 165723125265851 splits4 82861562633993 254926 && (cover leaf 165723125265851 splits4 82861562779665 254926 && (cover leaf 165723125265851 splits4 82861562852501 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard341, shard342, shard343, shard344⟩
private theorem shard346 : cover leaf 165723125265851 splits4 82861562661241 254926 := by decide +kernel
private theorem shard347 : cover leaf 165723125265851 splits4 82861562879749 254926 := by decide +kernel
private theorem shard348 : cover leaf 165723125265851 splits4 82861562770495 254926 := by decide +kernel
private theorem shard349 : cover leaf 165723125265851 splits4 82861562843331 254926 := by decide +kernel
private theorem shard345 : cover leaf 165723125265851 splits3 82861562661241 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562661241 254926 && (cover leaf 165723125265851 splits4 82861562879749 254926 && (cover leaf 165723125265851 splits4 82861562770495 254926 && (cover leaf 165723125265851 splits4 82861562843331 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard346, shard347, shard348, shard349⟩
private theorem shard351 : cover leaf 165723125265851 splits4 82861562840973 254926 := by decide +kernel
private theorem shard352 : cover leaf 165723125265851 splits4 82861562804555 254926 := by decide +kernel
private theorem shard353 : cover leaf 165723125265851 splits4 82861562695301 254926 := by decide +kernel
private theorem shard354 : cover leaf 165723125265851 splits4 82861562768137 254926 := by decide +kernel
private theorem shard350 : cover leaf 165723125265851 splits3 82861562658883 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562840973 254926 && (cover leaf 165723125265851 splits4 82861562804555 254926 && (cover leaf 165723125265851 splits4 82861562695301 254926 && (cover leaf 165723125265851 splits4 82861562768137 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard351, shard352, shard353, shard354⟩
private theorem shard356 : cover leaf 165723125265851 splits4 82861562708925 254926 := by decide +kernel
private theorem shard357 : cover leaf 165723125265851 splits4 82861562672507 254926 := by decide +kernel
private theorem shard358 : cover leaf 165723125265851 splits4 82861562818179 254926 := by decide +kernel
private theorem shard359 : cover leaf 165723125265851 splits4 82861562636089 254926 := by decide +kernel
private theorem shard355 : cover leaf 165723125265851 splits3 82861562636089 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562708925 254926 && (cover leaf 165723125265851 splits4 82861562672507 254926 && (cover leaf 165723125265851 splits4 82861562818179 254926 && (cover leaf 165723125265851 splits4 82861562636089 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard356, shard357, shard358, shard359⟩
private theorem shard361 : cover leaf 165723125265851 splits4 82861562831803 254926 := by decide +kernel
private theorem shard362 : cover leaf 165723125265851 splits4 82861562795385 254926 := by decide +kernel
private theorem shard363 : cover leaf 165723125265851 splits4 82861562686131 254926 := by decide +kernel
private theorem shard364 : cover leaf 165723125265851 splits4 82861562758967 254926 := by decide +kernel
private theorem shard360 : cover leaf 165723125265851 splits3 82861562649713 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562831803 254926 && (cover leaf 165723125265851 splits4 82861562795385 254926 && (cover leaf 165723125265851 splits4 82861562686131 254926 && (cover leaf 165723125265851 splits4 82861562758967 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard361, shard362, shard363, shard364⟩
theorem coverFrom115Prefix2 : cover leaf 165723125265851 splits2 82861562632945 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562638185 36418 && (cover leaf 165723125265851 splits3 82861562644997 36418 && (cover leaf 165723125265851 splits3 82861562651809 36418 && (cover leaf 165723125265851 splits3 82861562665433 36418 && (cover leaf 165723125265851 splits3 82861562656263 36418 && (cover leaf 165723125265851 splits3 82861562637923 36418 && (cover leaf 165723125265851 splits3 82861562637661 36418 && (cover leaf 165723125265851 splits3 82861562658097 36418 && (cover leaf 165723125265851 splits3 82861562657835 36418 && (cover leaf 165723125265851 splits3 82861562666743 36418 && (cover leaf 165723125265851 splits3 82861562637137 36418 && (cover leaf 165723125265851 splits3 82861562643949 36418 && (cover leaf 165723125265851 splits3 82861562657573 36418 && (cover leaf 165723125265851 splits3 82861562641591 36418 && (cover leaf 165723125265851 splits3 82861562648141 36418 && (cover leaf 165723125265851 splits3 82861562666219 36418 && (cover leaf 165723125265851 splits3 82861562641067 36418 && (cover leaf 165723125265851 splits3 82861562647879 36418 && (cover leaf 165723125265851 splits3 82861562643163 36418 && (cover leaf 165723125265851 splits3 82861562633993 36418 && (cover leaf 165723125265851 splits3 82861562661241 36418 && (cover leaf 165723125265851 splits3 82861562658883 36418 && (cover leaf 165723125265851 splits3 82861562636089 36418 && (cover leaf 165723125265851 splits3 82861562649713 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard245, shard250, shard255, shard260, shard265, shard270, shard275, shard280, shard285, shard290, shard295, shard300, shard305, shard310, shard315, shard320, shard325, shard330, shard335, shard340, shard345, shard350, shard355, shard360⟩
#print axioms coverFrom115Prefix2
end Sieve
