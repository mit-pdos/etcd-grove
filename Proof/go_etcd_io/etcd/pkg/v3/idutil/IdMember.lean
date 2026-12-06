/-
**A member's share of the cluster's request-id claims, sealed** (the one-`NewServer`-spec plan's M1,
`notes/etcd-one-spec-plan.md` §2.3 and "M1 decisions 2", 2026-12-06). Lean-first.

`idutil.idMember ids key pfx Φs` (sealed): the member of prefix `pfx`'s rows of the cluster's claims
(`idClusterInv` at the claimers' facts `Φs`), its prefix's generators' facts (`idPfxInv`), its key's facts at
`key` (`idKeyFactAt`), the id `0` unclaimable (`idNoZero`), its share and its wait registry's token. It names
nothing of etcdserver: the server passes its facts `srvFloorFacts` (`srvReqIds`, etcdserver's `InvReqIds`).
Intro and elimination laws (`idMember_intro`, `idMember_elim`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The member of prefix `pfx`'s share of the cluster's claims** (sealed; `NewServer`'s request-id rows, §2.3):
the names' prefix is `pfx`, the cluster's claims at the claimers' facts `Φs`, the prefix's generators' facts, the
member's key's facts at `key`, no claim of `0`, the member's share and its wait registry's token. -/
@[no_expose] def idutil.idMember {X : Type} [Pos.Countable X] (ids : IdNames) (key : X) (pfx : w64)
    (Φs : X → w64 → List w8 → GName → IProp GF) : IProp GF :=
  iprop(⌜ids.pfx = pfx⌝ ∗ idClusterInv ids.issued ids.cnt ids.wn ids.fs ids.gen Φs ∗ idPfxInv ids.gen pfx ∗
    idKeyFactAt ids.fs ids.key key ∗ idNoZero ids ∗ idShare ids ∗ idWaitTok ids)

/-- **`idMember`'s introduction** (the producers': `srvClusterBoot_alloc`'s and `srvMemberBoot_alloc`'s rows). -/
theorem idutil.idMember_intro {X : Type} [Pos.Countable X] (ids : IdNames) (key : X) (pfx : w64)
    (Φs : X → w64 → List w8 → GName → IProp GF) (hp : ids.pfx = pfx) :
    idClusterInv ids.issued ids.cnt ids.wn ids.fs ids.gen Φs ∗ idPfxInv ids.gen ids.pfx ∗
      idKeyFactAt ids.fs ids.key key ∗ idNoZero ids ∗ idShare ids ∗ idWaitTok ids ⊢
    idutil.idMember ids key pfx Φs := by
  subst hp
  unfold idutil.idMember
  iintro H
  isplitr
  · ipureintro; exact hp
  · iexact H

/-- **`idMember`'s elimination** to today's pieces (`NewServer`'s `Hidc`, `Hpfxi`, `Hidk`, `HNZ0`, `Hids`,
`Hwtok` and the premise on `ids.pfx`). -/
theorem idutil.idMember_elim {X : Type} [Pos.Countable X] (ids : IdNames) (key : X) (pfx : w64)
    (Φs : X → w64 → List w8 → GName → IProp GF) :
    idutil.idMember ids key pfx Φs ⊢
      ⌜ids.pfx = pfx⌝ ∗ idClusterInv ids.issued ids.cnt ids.wn ids.fs ids.gen Φs ∗ idPfxInv ids.gen ids.pfx ∗
        idKeyFactAt ids.fs ids.key key ∗ idNoZero ids ∗ idShare ids ∗ idWaitTok ids := by
  unfold idutil.idMember
  iintro ⟨%hp, H⟩
  subst hp
  isplitr
  · ipureintro; rfl
  · iexact H

end defs

end EtcdGrove
end Perennial

end
