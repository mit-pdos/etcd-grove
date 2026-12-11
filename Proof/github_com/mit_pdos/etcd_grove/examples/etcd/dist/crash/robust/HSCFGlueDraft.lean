/- Lean-first (no Rocq counterpart).

**SCRATCH (d4-hscf-glue, 2026-12-11): F14, `cl.Rk0`'s source on the first start** (`notes/hsc-laws.md`, hSCF table).
Not a statement of record: the drafts of the fix live here until the lead posts them and E OKs.

1. The defect: at `DataClF.at γ` (`Rk0 := False`), `btfDataC_okC`'s `hE0` and `hE` refute each other
   (`f14_okC_at_token`, `f14_okC_at_inconsistent`): `BtFData.ok (btfDataC P)` has no discharge, and is false, since its
   `∀ cl` reaches `.at` and nothing on `hFd → hTD → hTM → hSS` carries `Rk0`.
2. The fix's hard steps: the boot's two authorities are the generation client's `Rk0` at `atK` (`f14_auth_Rk0`, at
   M5's `kbRunClF`, the names `κ.pf = n.γpf`, `κ.ph = n.γph`); the amended `hFd` (inputs `cl.Rk0`, `DirFits`, the
   step and fresh laws) holds at `btfDataC` with a concrete rest `f14E` (`f14_hFd`) which gives `hE` (`f14_hE`); the
   laws hold at `atK` (`f14_atK_step`, `f14_atK_fresh`); at `.at` the new input is `False` (`f14_at_vacuous`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFDataOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.KBnoneWitness

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section f14
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-! ### 1. The defect -/

/-- **(F14 countermodel)** At the lineage client `F.at γ` (`Rk0 := False`, `CompRealize.lean:238`), `btfDataC_okC`'s
`hE0` (the rest `E` from nothing) and `hE` (`E` with the open token gives `cl.Rk0`) turn the first open's token into
`False`. -/
theorem f14_okC_at_token (F : DataClF GF) (γ : GName)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hE0 : ∀ cfg (dc : DataN) cl g γt (d : DataAbs), dc.dd = cfg.DataDir' → d.pend = none →
      ⊢ |==> E cfg dc cl g γt d)
    (hE : ∀ cfg dc cl g γt d, dataOpenTok cl g ∗ E cfg dc cl g γt d ⊢
      ⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ btfOpenE cfg cl g)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (g : DataG) (γt : GName) (d : DataAbs)
    (hdd : dc.dd = cfg.DataDir') (hpn : d.pend = none) :
    token (GF := GF) g.γfo ⊢ |==> False := by
  iintro Ht
  imod (hE0 cfg dc (F.at γ) g γt d hdd hpn) with HE
  ihave H := hE cfg dc (F.at γ) g γt d $$ [Ht HE]
  · unfold dataOpenTok; iframe Ht HE
  icases H with ⟨-, HR, -⟩
  imodintro
  iexact HR

/-- **(F14) `btfDataC_okC`'s premises are inconsistent**: with any data state at `pend = none` and directory names, the
token's allocation gives `⊢ False`. So `btfDataC_okC` can never be applied, at any `P`. -/
theorem f14_okC_at_inconsistent (F : DataClF GF) (γ : GName)
    (E : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF)
    (hE0 : ∀ cfg (dc : DataN) cl g γt (d : DataAbs), dc.dd = cfg.DataDir' → d.pend = none →
      ⊢ |==> E cfg dc cl g γt d)
    (hE : ∀ cfg dc cl g γt d, dataOpenTok cl g ∗ E cfg dc cl g γt d ⊢
      ⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ btfOpenE cfg cl g)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (g0 : DataG) (γt : GName) (d : DataAbs)
    (hdd : dc.dd = cfg.DataDir') (hpn : d.pend = none) :
    ⊢ |==> (False : IProp GF) := by
  iintro
  imod (token_alloc (GF := GF)) with ⟨%γ', Ht⟩
  iapply (f14_okC_at_token F γ E hE0 hE cfg dc { g0 with γfo := γ' } γt d hdd hpn)
  iexact Ht

/-! ### 2. The fix's hard steps -/

/-- **(F14 fix, the chain's end) The boot's two authorities are the generation client's `Rk0`** at M5's client
(`kbRunClF`), at the run's key `keyOf C.γ n.ρo n.γq n.γpf n.γph`: `κ.pf = n.γpf`, `κ.ph = n.γph` (`kbPk`). This is what
the glue's `hPk` (or a `DataClF` law `PkOf`) states, at the one client family. -/
theorem f14_auth_Rk0 (imgC : w64 → Data → IProp GF) (hImgT : ∀ i D, Timeless (imgC i D))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (γkb : GName) (γr : SrvRaft) (ρo : ReqNames)
    (q pf ph : GName) :
    monoNatAuthOwn (GF := GF) pf 1 0 ∗ monoNatAuthOwn ph 1 0 ⊢
      ((bkImage.kbRunClF imgC hImgT IC Out).atK γkb
        ((bkImage.kbRunClF imgC hImgT IC Out).keyOf γr ρo q pf ph)).Rk0 := by
  show _ ⊢ bkImage.kbPk ((γr.cl, γr.boot), ρo, q, pf, ph)
  unfold bkImage.kbPk
  iintro ⟨Hpf, Hph⟩
  iframe Hpf Hph

/-- **(F14 fix) The draft `DataClF` law** (or the glue's hypothesis `hPk`): the boot's two fresh authorities give the
key's `Pk`. -/
abbrev f14PkOf.law (F : DataClF GF) : Prop :=
  ∀ (γr : SrvRaft) (ρ : ReqNames) (q p ph : GName),
    monoNatAuthOwn (GF := GF) p 1 0 ∗ monoNatAuthOwn ph 1 0 ⊢ F.Pk (F.keyOf γr ρ q p ph)

/-- `f14PkOf.law` at M5's client. -/
theorem f14PkOf_kbRun (imgC : w64 → Data → IProp GF) (hImgT : ∀ i D, Timeless (imgC i D))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) :
    f14PkOf.law (bkImage.kbRunClF imgC hImgT IC Out) := by
  intro γr ρ q p ph
  show _ ⊢ bkImage.kbPk ((γr.cl, γr.boot), ρ, q, p, ph)
  unfold bkImage.kbPk
  iintro ⟨Hp, Hph⟩
  iframe Hp Hph

/-- **The rest `E` at the amended `hFd`** (a candidate for `btfDataC_okC`'s `E`): the pure facts, code's first payload's
input `cl.Rk0` (now an input of `hFd`), the client's step law and fresh law (now premises of `hFd`). -/
def f14E (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (_g : DataG)
    (_γt : GName) (d : DataAbs) : IProp GF :=
  iprop(⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ kbStepI cl.KBc cl.IC ∗ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅))

/-- **`hE` at `f14E`** (`btfDataC_okC`'s): the open token and the rest give the open's inputs `btfOpenE`. -/
theorem f14_hE (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) :
    dataOpenTok cl g ∗ f14E cfg dc cl g γt d ⊢
      ⌜d.pend = none ∧ Fs.DirFits dc.dd⌝ ∗ cl.Rk0 ∗ btfOpenE cfg cl g := by
  unfold dataOpenTok f14E btfOpenE btfOpenRes
  iintro ⟨Ht, %hp, HR, #Hst, #Hfr⟩
  iframe Ht HR Hst Hfr
  ipureintro; exact hp

/-- **The amended `hFd` at `btfDataC P`** (the draft `BtFData.ok.hFd`: inputs gain `cl.Rk0`, premises gain the data
directory's fit and the client's step and fresh laws), at `P.Fd = (btfFdX ∨ btfFdS) ∗ f14E`: what `btfDataC_okC`'s
`hFd` argument becomes, with `hE0` gone. -/
theorem f14_hFd (P : BtFDataP GF)
    (hFdE : ∀ cfg dc cl g γt d, P.Fd cfg dc cl g γt d =
      iprop((btfFdX dc cl g γt d ∨ btfFdS dc cl g γt d) ∗ f14E cfg dc cl g γt d)) :
    ∀ cfg dc (cl : DataCl GF) g γt (a : WalA GF) (γnm γds : GName) (d : DataAbs), dc.dd = cfg.DataDir' →
      d.pend = none → Fs.DirFits dc.dd → (⊢ kbStepI cl.KBc cl.IC) →
      (⊢ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅)) →
      ⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
          iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) -∗
        isDataStore dc cl g γt -∗ dataCodeF dc cl g d -∗ cl.Rk0 ==∗ (btfDataC P).Fd cfg dc cl g γt d := by
  intro cfg dc cl g γt a γnm γds d hdd hpn hfit hst hfr
  simp only [btfDataC, hFdE]
  iintro _ #Hs Hc HR
  ihave #Hst := hst
  ihave #Hfr := hfr
  imodintro
  isplitl [Hc]
  · iunfold dataCodeF at Hc
    icases Hc with (⟨%x, Hx, HxE⟩ | HS)
    · ileft; iunfold btfFdX; iframe Hs; iexists x; iframe Hx HxE
    · iright; iunfold btfFdS; iframe Hs HS
  · unfold f14E
    iframe HR Hst Hfr
    ipureintro; exact ⟨hpn, hfit⟩

/-- **The step law at the generation client** (`bootFirstS`'s new premise, at the glue's `atK`): `DataClF.KBstep`. -/
theorem f14_atK_step (F : DataClF GF) (γ : GName) (κ : F.Key) :
    ⊢ kbStepI (F.atK γ κ).KBc (F.atK γ κ).IC :=
  F.KBstep γ κ

/-- **The fresh law at the generation client** (`bootFirstS`'s new premise, at the glue's `atK`): `DataClF.KBfresh`. -/
theorem f14_atK_fresh (F : DataClF GF) (γ : GName) (κ : F.Key) :
    ⊢ □ ((F.atK γ κ).KBown ∗ (F.atK γ κ).Rk0 ==∗ (F.atK γ κ).KBc ∅ ∅) := by
  iintro !> H
  iapply (F.KBfresh γ κ)
  iexact H

/-- **Nothing needs `Rk0` at `.at`**: there the amended `hFd`'s new input is `False`, so the law is vacuous at the lineage
client (no restriction of `BtFData.ok`'s `∀ cl` needed). -/
theorem f14_at_vacuous (F : DataClF GF) (γ : GName) (Q : IProp GF) : (F.at γ).Rk0 ⊢ Q := by
  iintro H
  iexfalso
  iexact H

end f14

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
