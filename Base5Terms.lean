import ListedCover
namespace Base5
open Sieve PowerCover PowerRelations Listed
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def terms : List Nat := [7, 8, 10, 12, 16, 18, 22, 24, 28, 36, 42, 48, 66, 72, 78, 84, 108, 114, 132, 156, 162, 198, 204, 276, 282, 288, 318, 336, 492, 504, 546, 582, 612, 624, 666, 864, 882, 1044, 1134, 1218, 1242, 1326, 1452, 1998, 2136, 2472, 2922, 3234, 3948, 4032, 4572, 4914, 6342, 7728, 10164, 10458, 10914, 17514, 28434, 74382, 100674, 344946, 501228, 1172052, 2062662, 7726572]
theorem positive : terms.all (accepts 5) := by decide +kernel
end Base5
