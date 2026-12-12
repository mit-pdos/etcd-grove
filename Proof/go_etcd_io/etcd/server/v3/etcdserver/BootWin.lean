/- Lean-first (no Rocq counterpart).

**The rest buckets as the first start's creators leave them** (I-B, I-F; ledger 2026-12-12, "`dbCert` at stored index
0: the boot window's commit points", c8397ab880, approved by the coordinator; one definition shared by D10's `dbCert`
boot-window arm, `skel/DbCert.lean`'s `bootWin`, and D11's `restImg` `A = []` arm, ledger 0d4a8fe4b5). Inside the
first start's boot window (`bootstrap.go:342`, `:588`; `server.go:358-402` at the fork pin `8b012706e4ed`) every rest
bucket is absent or as its creator leaves it: `restBootBk`'s, with the auth buckets as `NewAuthStore` leaves them
(`authBucketsAfter`, the revision `1`).

Defs tier: two definitions. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- **The rest buckets as their creators leave them on a fresh data directory** (I-B, I-F; see the module
docstring): `restBootBk` with the auth buckets `NewAuthStore`'s (`authBucketsAfter`). -/
def bootRestView [GooseExts] : GMap GoString backend.BktData := authBucketsAfter restBootBk

/-- **A rest bucket `n` of the boot window** (ledger 2026-12-12, a673a8a6f3): absent, created and still empty (the
auth buckets between `CreateAuthBuckets`' session and `commitRevision`'s, `auth/store.go:977-997`), or as its creator
leaves it (`bootRestView`). -/
def bootBkOk [GooseExts] (n : GoString) (v : Option backend.BktData) : Prop :=
  v = none ∨ v = some ∅ ∨ v = bootRestView.lookup n

end EtcdGrove
end Perennial
