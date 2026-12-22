/-
**What the storage-version monitor's goroutine lends for a use of the backend** (#102 item 11 stage 2, 2026-12-22): a
reader's token of the server's current backend, and its shared contract, for the time the caller holds `s.bemu`'s read lock.
A definition file: the server's `StorageVersion` and the adapter's `UpdateStorageVersion` take it. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`Tok` lends a reader's token of the current backend** (persistent). Whoever holds `s.bemu`'s read lock has a share of
`γbe`, which names the current backend `d` (`bemuP`); for that share, `Tok` and a later credit it gets a backend `d'` with the
same names and location, its shared contract (`srvBeRO`) and a reader's token (`bkRT`: a reader slot and a share of the backend
open, so `Cleanup` has not closed it), and gives the token back for the share and `Tok`. -/
def srvBkLend (γbe : GName) (Tok : IProp GF) : IProp GF :=
  iprop(□ ∀ d : mvcc.KBReal, Tok -∗ £ 1 -∗ dghostVar γbe (DFrac.own sync.rfrac.half.half) (bkKey d) ={⊤}=∗
    ∃ d' : mvcc.KBReal, ⌜bkKey d = bkKey d'⌝ ∗ srvBeRO d' ∗ apply.bkRT d' ∗
      (apply.bkRT d' ={⊤}=∗ Tok ∗ dghostVar γbe (DFrac.own sync.rfrac.half.half) (bkKey d)))

instance srvBkLend_persistent (γbe : GName) (Tok : IProp GF) : Persistent (srvBkLend γbe Tok) := by
  unfold srvBkLend; infer_instance

end defs

end EtcdGrove
end Perennial
