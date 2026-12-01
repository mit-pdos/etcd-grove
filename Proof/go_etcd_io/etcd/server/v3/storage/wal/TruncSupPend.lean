/- Lean-first (no Rocq counterpart).

# The truncate's first step from a pending tail (I3b, `wal-tc18`; pure)

`ZeroToEnd`'s truncate at the write position of the tail `ReadAll` registered, once the lent token
says F-Z or `TailPend` (`walLentRes_pendStop`, `TailZK.zp`): its first step's crash condition is
`crashOkA_tailPend` when the tail is pending (nothing written past the start's frames, the length word
at `wr` zero), `tailCrashStep_rzStart` (F-Z) otherwise.

(`rzSeg_zf` moved to `RzWals.lean`, W1-L.)
(P6 item 2: the pending first step is `rzStart_pureR`'s, `TailCrashRep.lean`: `TailPend` is `RepOld`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TruncSupPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailCrashPend

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

end WalFs
end EtcdGrove
end Perennial

end
