/- Lean-first (no Rocq counterpart).

**C12's read of the open backend** (I-B, I-CU; walcu, 2026-12-12, coordinator: a named law over restartwalk's `MR`
text, discharged at the D10 merge). `catchUpWithBackend` (etcd fork `8b012706e4ed`, `bootstrap.go:784, 791`) calls
`be.ReadTx()` twice, reading the consistent index and term (`schema.ReadConsistentIndex`) and the raft-term key
(`schema.ReadConsistentIndexRaftTerm`). The law: each call returns a reader with `metaReadTxR` (restartwalk's `MR`,
`MetaReadR.lean`) whose views are pinned to the open backend's data `D` (the index and term `metaIdx D`,
`metaTermOf D`; the raft-term key `metaRaftTermOf D`), and the reader's token.

Defs tier: the law's statement and a lemma. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps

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

/-- **`be.ReadTx()` on the open backend** (I-B; named law, D10): from `BR γd be D` (given back), a reader `rt` with
`metaReadTxR` at views pinned to `D` and its token `RT`; the open backend is not the nil interface (the call's
receiver, `be.ReadTx()`, a method of the interface value `be = .ok bi`). -/
abbrev mrReadTx.law (BR MR : GName → GoInterface → backend.Data → IProp GF) : Prop :=
  (∀ (γd : GName) (be : GoInterface) (D : backend.Data),
    BR γd be D ⊢ BR γd be D ∗ ⌜∃ bi : GoInterfaceOk, be = GoInterface.ok bi⌝) ∧
  ∀ (γd : GName) (bi : GoInterfaceOk) (D : backend.Data),
  {{ BR γd (GoInterface.ok bi) D ∗ MR γd (GoInterface.ok bi) D }}
    (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
  {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); BR γd (GoInterface.ok bi) D ∗ MR γd (GoInterface.ok bi) D ∗
      ∃ (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF) (ViewR : Option (w64 × w64) → IProp GF),
        metaReadTxR rt E View RT ViewR ∗ RT ∗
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

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial
