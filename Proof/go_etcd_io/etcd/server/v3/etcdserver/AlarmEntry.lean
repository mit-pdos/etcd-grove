/-
**The alarm request, purely** (`irrAlarm am`): `&pb.InternalRaftRequest{Alarm: r}` for `r` holding
`am` (its `Action`, `Alarm` and `MemberID`), `apply.irrEmpty` with the one field, as the auth requests'
(`AuthEntry.lean`). `EtcdServer.Alarm`'s spec takes `raftRequest` on it as the contract `authRaftOk`
(`reqPropOk` has no alarm request: `rqOk .alarm` is `False`, `apply/Chain.lean`; #89's step 3 adds it).
Lean-first (no Rocq counterpart); #89 step 5 (2026-12-10).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `&pb.InternalRaftRequest{Alarm: r}` for `r` holding `am`. -/
def irrAlarm (am : apply.AlarmModel) : apply.IRRModel := { apply.irrEmpty with alarm := some am }

end EtcdGrove
end Perennial
