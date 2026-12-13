/- Lean-first (no Rocq counterpart).

**C12's read of the open backend** (I-B, I-CU; walcu, 2026-12-12, coordinator: a named law over restartwalk's `MR`
text, discharged at the D10 merge). `catchUpWithBackend` (etcd fork `8b012706e4ed`, `bootstrap.go:784, 791`) calls
`be.ReadTx()` twice, reading the consistent index and term (`schema.ReadConsistentIndex`) and the raft-term key
(`schema.ReadConsistentIndexRaftTerm`). The law: each call returns a reader with `metaReadTxR` (restartwalk's `MR`,
`MetaReadR.lean`) whose views are pinned to the open backend's data `D` (the index and term `metaIdx D`,
`metaTermOf D`; the raft-term key `metaRaftTermOf D`), and the reader's token. Arm B's `buildConfStateFromV3store(lg,
be)` (`bootstrap.go:825`) is the second law, `bcsBuild.law` (coordinator 2026-12-12, discharged by D10/kveq).

Defs tier: the law's statement and a lemma. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`be.ReadTx()` on the open backend** (I-B; named law, D10; W68 2026-12-12: `RT = BR` directly so
linear reader resources are borrowed and returned intact on `RUnlock` without leaking): from `BR γd be D`
(given back), a reader `rt` with `metaReadTxR` at views pinned to `D` using `BR γd (.ok bi) D` as its lock
token; the open backend is not the nil interface (the call's receiver, `be.ReadTx()`, a method of the
interface value `be = .ok bi`). -/
abbrev mrReadTx.law (BR MR : GName → GoInterface → backend.Data → IProp GF) : Prop :=
  (∀ (γd : GName) (be : GoInterface) (D : backend.Data),
    BR γd be D ⊢ BR γd be D ∗ ⌜∃ bi : GoInterfaceOk, be = GoInterface.ok bi⌝) ∧
  ∀ (γd : GName) (bi : GoInterfaceOk) (D : backend.Data),
  {{ BR γd (GoInterface.ok bi) D ∗ MR γd (GoInterface.ok bi) D }}
    (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
  {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); BR γd (GoInterface.ok bi) D ∗ MR γd (GoInterface.ok bi) D ∗
      ∃ (E : CoPset) (View : MetaCI → IProp GF) (ViewR : Option (w64 × w64) → IProp GF),
        metaReadTxR rt E View (BR γd (GoInterface.ok bi) D) ViewR ∗
        □ (|={⊤, E}=> ∃ m : MetaCI, View m ∗ ⌜m = (Skel.metaIdx D, metaTermOf D)⌝ ∗ (View m ={E, ⊤}=∗ True)) ∗
        □ (∀ x, ViewR x -∗ ⌜x = metaRaftTermOf D⌝) }}

/-- `metaReadTxR` gives `metaReadTx` (what `schema.ReadConsistentIndex.spec` takes): drop the raft-term key's read. -/
theorem metaReadTx_of_R (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) :
    metaReadTxR (GF := GF) rt E View RT ViewR ⊢ metaReadTx rt E View RT := by
  iintro #H
  iunfold metaReadTxR at H
  iunfold metaReadTx
  imodintro
  iintro %Φ
  imodintro
  iintro HRT HΦ
  iapply H $$ HRT
  inext
  iintro ⟨%Tok, HTok, #Hr, #Hsv, -, #Hun⟩
  iapply HΦ
  iexists Tok
  iframe HTok Hr Hsv Hun

/-- **`buildConfStateFromV3store(lg, be)` on the open backend** (I-B, I-CU; named law, D10/kveq; coordinator
2026-12-12): from `BR γd be D` (given back), a fresh conf state whose voters and learners are `D`'s stored members
(`v3ConfStateIs D`, the relation `buildConfStateFromV3store.spec` gives over the real backend: its voters and
learners slices owned, its other fields zero). The realization is `buildConfStateFromV3store.spec` at the real
backend's rows, which `BR` holds. -/
abbrev bcsBuild.law (BR : GName → GoInterface → backend.Data → IProp GF) : Prop :=
  ∀ (γd : GName) (bi : GoInterfaceOk) (D : backend.Data) (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗
      BR γd (GoInterface.ok bi) D }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store)) (Val #lg))
      (Val #(GoInterface.ok bi)))
  {{ (cs : go_etcd_io.raft.v3.raftpb.ConfState), RET #cs; BR γd (GoInterface.ok bi) D ∗
      ∃ c : ConfStateM,
        ⌜v3ConfStateIs D c ∧ cs = { (zero_val go_etcd_io.raft.v3.raftpb.ConfState) with
          Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
        cs.Voters' ↦* c.Voters' ∗ cs.Learners' ↦* c.Learners' }}

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial
