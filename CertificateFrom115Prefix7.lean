import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard851 : cover leaf 165723125265851 splits4 82861562798035 254926 := by decide +kernel
private theorem shard852 : cover leaf 165723125265851 splits4 82861562761617 254926 := by decide +kernel
private theorem shard853 : cover leaf 165723125265851 splits4 82861562652363 254926 := by decide +kernel
private theorem shard854 : cover leaf 165723125265851 splits4 82861562725199 254926 := by decide +kernel
private theorem shard850 : cover leaf 165723125265851 splits3 82861562652363 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562798035 254926 && (cover leaf 165723125265851 splits4 82861562761617 254926 && (cover leaf 165723125265851 splits4 82861562652363 254926 && (cover leaf 165723125265851 splits4 82861562725199 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard851, shard852, shard853, shard854⟩
private theorem shard856 : cover leaf 165723125265851 splits4 82861562732011 254926 := by decide +kernel
private theorem shard857 : cover leaf 165723125265851 splits4 82861562695593 254926 := by decide +kernel
private theorem shard858 : cover leaf 165723125265851 splits4 82861562841265 254926 := by decide +kernel
private theorem shard859 : cover leaf 165723125265851 splits4 82861562659175 254926 := by decide +kernel
private theorem shard855 : cover leaf 165723125265851 splits3 82861562659175 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562732011 254926 && (cover leaf 165723125265851 splits4 82861562695593 254926 && (cover leaf 165723125265851 splits4 82861562841265 254926 && (cover leaf 165723125265851 splits4 82861562659175 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard856, shard857, shard858, shard859⟩
private theorem shard861 : cover leaf 165723125265851 splits4 82861562665987 254926 := by decide +kernel
private theorem shard862 : cover leaf 165723125265851 splits4 82861562884495 254926 := by decide +kernel
private theorem shard863 : cover leaf 165723125265851 splits4 82861562775241 254926 := by decide +kernel
private theorem shard864 : cover leaf 165723125265851 splits4 82861562848077 254926 := by decide +kernel
private theorem shard860 : cover leaf 165723125265851 splits3 82861562665987 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562665987 254926 && (cover leaf 165723125265851 splits4 82861562884495 254926 && (cover leaf 165723125265851 splits4 82861562775241 254926 && (cover leaf 165723125265851 splits4 82861562848077 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard861, shard862, shard863, shard864⟩
private theorem shard866 : cover leaf 165723125265851 splits4 82861562788865 254926 := by decide +kernel
private theorem shard867 : cover leaf 165723125265851 splits4 82861562752447 254926 := by decide +kernel
private theorem shard868 : cover leaf 165723125265851 splits4 82861562643193 254926 := by decide +kernel
private theorem shard869 : cover leaf 165723125265851 splits4 82861562716029 254926 := by decide +kernel
private theorem shard865 : cover leaf 165723125265851 splits3 82861562643193 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562788865 254926 && (cover leaf 165723125265851 splits4 82861562752447 254926 && (cover leaf 165723125265851 splits4 82861562643193 254926 && (cover leaf 165723125265851 splits4 82861562716029 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard866, shard867, shard868, shard869⟩
private theorem shard871 : cover leaf 165723125265851 splits4 82861562779695 254926 := by decide +kernel
private theorem shard872 : cover leaf 165723125265851 splits4 82861562743277 254926 := by decide +kernel
private theorem shard873 : cover leaf 165723125265851 splits4 82861562634023 254926 := by decide +kernel
private theorem shard874 : cover leaf 165723125265851 splits4 82861562706859 254926 := by decide +kernel
private theorem shard870 : cover leaf 165723125265851 splits3 82861562634023 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562779695 254926 && (cover leaf 165723125265851 splits4 82861562743277 254926 && (cover leaf 165723125265851 splits4 82861562634023 254926 && (cover leaf 165723125265851 splits4 82861562706859 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard871, shard872, shard873, shard874⟩
private theorem shard876 : cover leaf 165723125265851 splits4 82861562761355 254926 := by decide +kernel
private theorem shard877 : cover leaf 165723125265851 splits4 82861562724937 254926 := by decide +kernel
private theorem shard878 : cover leaf 165723125265851 splits4 82861562870609 254926 := by decide +kernel
private theorem shard879 : cover leaf 165723125265851 splits4 82861562688519 254926 := by decide +kernel
private theorem shard875 : cover leaf 165723125265851 splits3 82861562652101 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562761355 254926 && (cover leaf 165723125265851 splits4 82861562724937 254926 && (cover leaf 165723125265851 splits4 82861562870609 254926 && (cover leaf 165723125265851 splits4 82861562688519 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard876, shard877, shard878, shard879⟩
private theorem shard881 : cover leaf 165723125265851 splits4 82861562724675 254926 := by decide +kernel
private theorem shard882 : cover leaf 165723125265851 splits4 82861562688257 254926 := by decide +kernel
private theorem shard883 : cover leaf 165723125265851 splits4 82861562833929 254926 := by decide +kernel
private theorem shard884 : cover leaf 165723125265851 splits4 82861562651839 254926 := by decide +kernel
private theorem shard880 : cover leaf 165723125265851 splits3 82861562651839 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562724675 254926 && (cover leaf 165723125265851 splits4 82861562688257 254926 && (cover leaf 165723125265851 splits4 82861562833929 254926 && (cover leaf 165723125265851 splits4 82861562651839 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard881, shard882, shard883, shard884⟩
private theorem shard886 : cover leaf 165723125265851 splits4 82861562781529 254926 := by decide +kernel
private theorem shard887 : cover leaf 165723125265851 splits4 82861562745111 254926 := by decide +kernel
private theorem shard888 : cover leaf 165723125265851 splits4 82861562635857 254926 := by decide +kernel
private theorem shard889 : cover leaf 165723125265851 splits4 82861562708693 254926 := by decide +kernel
private theorem shard885 : cover leaf 165723125265851 splits3 82861562635857 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562781529 254926 && (cover leaf 165723125265851 splits4 82861562745111 254926 && (cover leaf 165723125265851 splits4 82861562635857 254926 && (cover leaf 165723125265851 splits4 82861562708693 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard886, shard887, shard888, shard889⟩
private theorem shard891 : cover leaf 165723125265851 splits4 82861562744849 254926 := by decide +kernel
private theorem shard892 : cover leaf 165723125265851 splits4 82861562708431 254926 := by decide +kernel
private theorem shard893 : cover leaf 165723125265851 splits4 82861562854103 254926 := by decide +kernel
private theorem shard894 : cover leaf 165723125265851 splits4 82861562672013 254926 := by decide +kernel
private theorem shard890 : cover leaf 165723125265851 splits3 82861562635595 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562744849 254926 && (cover leaf 165723125265851 splits4 82861562708431 254926 && (cover leaf 165723125265851 splits4 82861562854103 254926 && (cover leaf 165723125265851 splits4 82861562672013 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard891, shard892, shard893, shard894⟩
private theorem shard896 : cover leaf 165723125265851 splits4 82861562717339 254926 := by decide +kernel
private theorem shard897 : cover leaf 165723125265851 splits4 82861562680921 254926 := by decide +kernel
private theorem shard898 : cover leaf 165723125265851 splits4 82861562826593 254926 := by decide +kernel
private theorem shard899 : cover leaf 165723125265851 splits4 82861562644503 254926 := by decide +kernel
private theorem shard895 : cover leaf 165723125265851 splits3 82861562644503 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562717339 254926 && (cover leaf 165723125265851 splits4 82861562680921 254926 && (cover leaf 165723125265851 splits4 82861562826593 254926 && (cover leaf 165723125265851 splits4 82861562644503 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard896, shard897, shard898, shard899⟩
private theorem shard901 : cover leaf 165723125265851 splits4 82861562651315 254926 := by decide +kernel
private theorem shard902 : cover leaf 165723125265851 splits4 82861562869823 254926 := by decide +kernel
private theorem shard903 : cover leaf 165723125265851 splits4 82861562760569 254926 := by decide +kernel
private theorem shard904 : cover leaf 165723125265851 splits4 82861562833405 254926 := by decide +kernel
private theorem shard900 : cover leaf 165723125265851 splits3 82861562651315 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562651315 254926 && (cover leaf 165723125265851 splits4 82861562869823 254926 && (cover leaf 165723125265851 splits4 82861562760569 254926 && (cover leaf 165723125265851 splits4 82861562833405 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard901, shard902, shard903, shard904⟩
private theorem shard906 : cover leaf 165723125265851 splits4 82861562840217 254926 := by decide +kernel
private theorem shard907 : cover leaf 165723125265851 splits4 82861562803799 254926 := by decide +kernel
private theorem shard908 : cover leaf 165723125265851 splits4 82861562694545 254926 := by decide +kernel
private theorem shard909 : cover leaf 165723125265851 splits4 82861562767381 254926 := by decide +kernel
private theorem shard905 : cover leaf 165723125265851 splits3 82861562658127 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562840217 254926 && (cover leaf 165723125265851 splits4 82861562803799 254926 && (cover leaf 165723125265851 splits4 82861562694545 254926 && (cover leaf 165723125265851 splits4 82861562767381 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard906, shard907, shard908, shard909⟩
private theorem shard911 : cover leaf 165723125265851 splits4 82861562708169 254926 := by decide +kernel
private theorem shard912 : cover leaf 165723125265851 splits4 82861562671751 254926 := by decide +kernel
private theorem shard913 : cover leaf 165723125265851 splits4 82861562817423 254926 := by decide +kernel
private theorem shard914 : cover leaf 165723125265851 splits4 82861562635333 254926 := by decide +kernel
private theorem shard910 : cover leaf 165723125265851 splits3 82861562635333 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562708169 254926 && (cover leaf 165723125265851 splits4 82861562671751 254926 && (cover leaf 165723125265851 splits4 82861562817423 254926 && (cover leaf 165723125265851 splits4 82861562635333 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard911, shard912, shard913, shard914⟩
private theorem shard916 : cover leaf 165723125265851 splits4 82861562765023 254926 := by decide +kernel
private theorem shard917 : cover leaf 165723125265851 splits4 82861562728605 254926 := by decide +kernel
private theorem shard918 : cover leaf 165723125265851 splits4 82861562874277 254926 := by decide +kernel
private theorem shard919 : cover leaf 165723125265851 splits4 82861562692187 254926 := by decide +kernel
private theorem shard915 : cover leaf 165723125265851 splits3 82861562655769 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562765023 254926 && (cover leaf 165723125265851 splits4 82861562728605 254926 && (cover leaf 165723125265851 splits4 82861562874277 254926 && (cover leaf 165723125265851 splits4 82861562692187 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard916, shard917, shard918, shard919⟩
private theorem shard921 : cover leaf 165723125265851 splits4 82861562662319 254926 := by decide +kernel
private theorem shard922 : cover leaf 165723125265851 splits4 82861562880827 254926 := by decide +kernel
private theorem shard923 : cover leaf 165723125265851 splits4 82861562771573 254926 := by decide +kernel
private theorem shard924 : cover leaf 165723125265851 splits4 82861562844409 254926 := by decide +kernel
private theorem shard920 : cover leaf 165723125265851 splits3 82861562662319 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562662319 254926 && (cover leaf 165723125265851 splits4 82861562880827 254926 && (cover leaf 165723125265851 splits4 82861562771573 254926 && (cover leaf 165723125265851 splits4 82861562844409 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard921, shard922, shard923, shard924⟩
private theorem shard926 : cover leaf 165723125265851 splits4 82861562643979 254926 := by decide +kernel
private theorem shard927 : cover leaf 165723125265851 splits4 82861562862487 254926 := by decide +kernel
private theorem shard928 : cover leaf 165723125265851 splits4 82861562753233 254926 := by decide +kernel
private theorem shard929 : cover leaf 165723125265851 splits4 82861562826069 254926 := by decide +kernel
private theorem shard925 : cover leaf 165723125265851 splits3 82861562643979 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562643979 254926 && (cover leaf 165723125265851 splits4 82861562862487 254926 && (cover leaf 165723125265851 splits4 82861562753233 254926 && (cover leaf 165723125265851 splits4 82861562826069 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard926, shard927, shard928, shard929⟩
private theorem shard931 : cover leaf 165723125265851 splits4 82861562691663 254926 := by decide +kernel
private theorem shard932 : cover leaf 165723125265851 splits4 82861562655245 254926 := by decide +kernel
private theorem shard933 : cover leaf 165723125265851 splits4 82861562800917 254926 := by decide +kernel
private theorem shard934 : cover leaf 165723125265851 splits4 82861562873753 254926 := by decide +kernel
private theorem shard930 : cover leaf 165723125265851 splits3 82861562655245 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562691663 254926 && (cover leaf 165723125265851 splits4 82861562655245 254926 && (cover leaf 165723125265851 splits4 82861562800917 254926 && (cover leaf 165723125265851 splits4 82861562873753 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard931, shard932, shard933, shard934⟩
private theorem shard936 : cover leaf 165723125265851 splits4 82861562880565 254926 := by decide +kernel
private theorem shard937 : cover leaf 165723125265851 splits4 82861562844147 254926 := by decide +kernel
private theorem shard938 : cover leaf 165723125265851 splits4 82861562734893 254926 := by decide +kernel
private theorem shard939 : cover leaf 165723125265851 splits4 82861562807729 254926 := by decide +kernel
private theorem shard935 : cover leaf 165723125265851 splits3 82861562662057 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562880565 254926 && (cover leaf 165723125265851 splits4 82861562844147 254926 && (cover leaf 165723125265851 splits4 82861562734893 254926 && (cover leaf 165723125265851 splits4 82861562807729 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard936, shard937, shard938, shard939⟩
private theorem shard941 : cover leaf 165723125265851 splits4 82861562730177 254926 := by decide +kernel
private theorem shard942 : cover leaf 165723125265851 splits4 82861562693759 254926 := by decide +kernel
private theorem shard943 : cover leaf 165723125265851 splits4 82861562839431 254926 := by decide +kernel
private theorem shard944 : cover leaf 165723125265851 splits4 82861562657341 254926 := by decide +kernel
private theorem shard940 : cover leaf 165723125265851 splits3 82861562657341 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562730177 254926 && (cover leaf 165723125265851 splits4 82861562693759 254926 && (cover leaf 165723125265851 splits4 82861562839431 254926 && (cover leaf 165723125265851 splits4 82861562657341 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard941, shard942, shard943, shard944⟩
private theorem shard946 : cover leaf 165723125265851 splits4 82861562721007 254926 := by decide +kernel
private theorem shard947 : cover leaf 165723125265851 splits4 82861562684589 254926 := by decide +kernel
private theorem shard948 : cover leaf 165723125265851 splits4 82861562830261 254926 := by decide +kernel
private theorem shard949 : cover leaf 165723125265851 splits4 82861562648171 254926 := by decide +kernel
private theorem shard945 : cover leaf 165723125265851 splits3 82861562648171 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562721007 254926 && (cover leaf 165723125265851 splits4 82861562684589 254926 && (cover leaf 165723125265851 splits4 82861562830261 254926 && (cover leaf 165723125265851 splits4 82861562648171 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard946, shard947, shard948, shard949⟩
private theorem shard951 : cover leaf 165723125265851 splits4 82861562711837 254926 := by decide +kernel
private theorem shard952 : cover leaf 165723125265851 splits4 82861562675419 254926 := by decide +kernel
private theorem shard953 : cover leaf 165723125265851 splits4 82861562821091 254926 := by decide +kernel
private theorem shard954 : cover leaf 165723125265851 splits4 82861562639001 254926 := by decide +kernel
private theorem shard950 : cover leaf 165723125265851 splits3 82861562639001 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562711837 254926 && (cover leaf 165723125265851 splits4 82861562675419 254926 && (cover leaf 165723125265851 splits4 82861562821091 254926 && (cover leaf 165723125265851 splits4 82861562639001 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard951, shard952, shard953, shard954⟩
private theorem shard956 : cover leaf 165723125265851 splits4 82861562636643 254926 := by decide +kernel
private theorem shard957 : cover leaf 165723125265851 splits4 82861562855151 254926 := by decide +kernel
private theorem shard958 : cover leaf 165723125265851 splits4 82861562745897 254926 := by decide +kernel
private theorem shard959 : cover leaf 165723125265851 splits4 82861562818733 254926 := by decide +kernel
private theorem shard955 : cover leaf 165723125265851 splits3 82861562636643 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562636643 254926 && (cover leaf 165723125265851 splits4 82861562855151 254926 && (cover leaf 165723125265851 splits4 82861562745897 254926 && (cover leaf 165723125265851 splits4 82861562818733 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard956, shard957, shard958, shard959⟩
private theorem shard961 : cover leaf 165723125265851 splits4 82861562759521 254926 := by decide +kernel
private theorem shard962 : cover leaf 165723125265851 splits4 82861562723103 254926 := by decide +kernel
private theorem shard963 : cover leaf 165723125265851 splits4 82861562868775 254926 := by decide +kernel
private theorem shard964 : cover leaf 165723125265851 splits4 82861562686685 254926 := by decide +kernel
private theorem shard960 : cover leaf 165723125265851 splits3 82861562650267 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562759521 254926 && (cover leaf 165723125265851 splits4 82861562723103 254926 && (cover leaf 165723125265851 splits4 82861562868775 254926 && (cover leaf 165723125265851 splits4 82861562686685 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard961, shard962, shard963, shard964⟩
private theorem shard966 : cover leaf 165723125265851 splits4 82861562882399 254926 := by decide +kernel
private theorem shard967 : cover leaf 165723125265851 splits4 82861562845981 254926 := by decide +kernel
private theorem shard968 : cover leaf 165723125265851 splits4 82861562736727 254926 := by decide +kernel
private theorem shard969 : cover leaf 165723125265851 splits4 82861562809563 254926 := by decide +kernel
private theorem shard965 : cover leaf 165723125265851 splits3 82861562663891 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562882399 254926 && (cover leaf 165723125265851 splits4 82861562845981 254926 && (cover leaf 165723125265851 splits4 82861562736727 254926 && (cover leaf 165723125265851 splits4 82861562809563 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard966, shard967, shard968, shard969⟩
theorem coverFrom115Prefix7 : cover leaf 165723125265851 splits2 82861562632975 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562652363 36418 && (cover leaf 165723125265851 splits3 82861562659175 36418 && (cover leaf 165723125265851 splits3 82861562665987 36418 && (cover leaf 165723125265851 splits3 82861562643193 36418 && (cover leaf 165723125265851 splits3 82861562634023 36418 && (cover leaf 165723125265851 splits3 82861562652101 36418 && (cover leaf 165723125265851 splits3 82861562651839 36418 && (cover leaf 165723125265851 splits3 82861562635857 36418 && (cover leaf 165723125265851 splits3 82861562635595 36418 && (cover leaf 165723125265851 splits3 82861562644503 36418 && (cover leaf 165723125265851 splits3 82861562651315 36418 && (cover leaf 165723125265851 splits3 82861562658127 36418 && (cover leaf 165723125265851 splits3 82861562635333 36418 && (cover leaf 165723125265851 splits3 82861562655769 36418 && (cover leaf 165723125265851 splits3 82861562662319 36418 && (cover leaf 165723125265851 splits3 82861562643979 36418 && (cover leaf 165723125265851 splits3 82861562655245 36418 && (cover leaf 165723125265851 splits3 82861562662057 36418 && (cover leaf 165723125265851 splits3 82861562657341 36418 && (cover leaf 165723125265851 splits3 82861562648171 36418 && (cover leaf 165723125265851 splits3 82861562639001 36418 && (cover leaf 165723125265851 splits3 82861562636643 36418 && (cover leaf 165723125265851 splits3 82861562650267 36418 && (cover leaf 165723125265851 splits3 82861562663891 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard850, shard855, shard860, shard865, shard870, shard875, shard880, shard885, shard890, shard895, shard900, shard905, shard910, shard915, shard920, shard925, shard930, shard935, shard940, shard945, shard950, shard955, shard960, shard965⟩
#print axioms coverFrom115Prefix7
end Sieve
