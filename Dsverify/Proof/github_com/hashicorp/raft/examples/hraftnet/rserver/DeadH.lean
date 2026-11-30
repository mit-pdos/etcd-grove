/-
(hraft_robust R6) **The dead crash state, heap-free** (`deadCoreH`): `deadCore` with the latest snapshot's
configuration slice (`cfgVal`'s `↦*□`, a points-to of the dead generation's heap, which a crash loses) replaced by
its servers' value `svs` (`⌜srvsOk γ svs⌝`). What survives a crash between generations (`rsrvM`, the phases `rstd`,
`rst`): `deadCore_toH` (from `deadCore` and the latest's servers), `deadCoreH_gen` (the same at the next generation's
heap, same Go context), `deadCoreH_lat` (back to `deadCore` in the new generation, at the snapshot store's view `lat'`
whose slice holds the same servers: `latEquiv`). (hraft_robust lo) It keeps `logOk` with its `fx` clause (whatever
`rc.fx`: `deadCore_toH` needs `rc.fx = true`, so it does not depend on `rc.fx`, `deadCoreH_fx`) and `RecOk`'s
prefix clause `recPre` (`deadCore_recPrefix` at the crash; `deadCoreH_hcont` reads it).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Crash
public import Dsverify.Proof.github_com.hashicorp.raft.core.LogOkLemmas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapInv

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet.disk

section deadH
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]

variable (γ : GNames) (i : SID)

instance latEquiv_persistent (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server) :
    Persistent (latEquiv (GF := GF) lat lat' svs) := by
  unfold latEquiv; split <;> infer_instance

/-- `latestOk` without the configuration's slice: its servers `svs` as a value. -/
def latestOkH (rc : RCtx GF) (lat : SnapLatest) (svs : List github_com.hashicorp.raft.Server) : IProp GF :=
  match lat with
  | none => iprop(True)
  | some (m, b) => iprop((∃ e : Entry, CIdx γ (uint.nat m.Index') e ∗
        ⌜e.term = uint.nat m.Term' ∧ 1 ≤ uint.nat m.Index'⌝) ∗
      rc.snapP (uint.nat m.Index') b ∗
      (⌜srvsOk γ svs⌝ ∗ snapCfg γ (uint.nat m.Index') (uint.nat m.ConfigurationIndex') svs) ∗
      ⌜m.Version' = W64 1 ∧ uint.nat m.Size' = b.length ∧
        b.length < 2 ^ 63 ∧ m.Peers' = slice.nil⌝)

/-- `latestDur` over `latestOkH`. -/
def latestDurH (rc : RCtx GF) (lat : SnapLatest) (svs : List github_com.hashicorp.raft.Server)
    (pend : Option (Nat × Nat × GoString)) (dp : Option DiscPend) : IProp GF :=
  iprop(latestOkH γ rc lat svs ∗
    (match pend with
      | none => ⌜lat = none⌝ ∨ ∃ (m : SnapshotMeta) (b : List w8), ⌜lat = some (m, b)⌝ ∗
          (durLb γ i (uint.nat m.Index') ∗ ⌜dp = none⌝ ∨ snapFollow γ i (uint.nat m.Index') (uint.nat m.Term') ∗
            ⌜∃ ℓ, dp = some ⟨uint.nat m.Index', uint.nat m.Term', ℓ⟩⌝ ∗
            ∃ a : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ uint.nat m.Index'⌝)
      | some (s, st, id) => ∃ (m : SnapshotMeta) (b : List w8) (a : Nat),
          ⌜lat = some (m, b) ∧ m.ID' = id ∧ uint.nat m.Index' = s ∧ uint.nat m.Term' = st ∧ a < s⌝ ∗
          snapFollow γ i s st ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a))

/-- `logOk` with its `fx` clause gives it at any `fx`. -/
theorem logOk_of_true {fx : Bool} {A : LogAbs} {L : RLog} {lo : Nat} (h : logOk true A L lo) : logOk fx A L lo :=
  ⟨h.1, h.2.1, fun _ => h.2.2 rfl⟩

/-- `RecOk`'s prefix clause on the dead state (a stored key at or below the latest snapshot's index means that
index is stored), with no discard pending: `deadCore_recPrefix` (the log store's exact `FirstIndex`, `rc.fx`). -/
def recPre (X : SrvDur) : Prop :=
  X.dp = none → ∀ k e, X.A.m.lookup k = some e → k ≤ latIdx X.lat → ∃ e', X.A.m.lookup (latIdx X.lat) = some e'

/-- With no snapshot, `recPre` holds (the only key at or below `0` is `0` itself). -/
theorem recPre_none (X : SrvDur) (h : X.lat = none) : recPre X := by
  intro _ k e hk hkl
  rw [h] at hkl ⊢
  have : k = 0 := by simp only [latIdx] at hkl; omega
  subst this
  exact ⟨e, hk⟩

/-- **The dead crash state, heap-free** (see the file header), with `RecOk`'s prefix clause (`recPre`, which
`deadCore_recPrefix` gives at the crash: it needs raft's invariant, which the restart's arm step reads under
`rgInv` from this state's owner). -/
def deadCoreH (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    ⌜logOk true X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1 ∧ (((∀ d, X.dp = some d → X.lo ≤ d.x) ∧
      (∀ x st id, X.pend = some (x, st, id) → (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1) ∧
      ((∀ d, X.dp = some d → X.c < d.x) ∧ ((X.tp = none ∨ X.dp = none) ∧
        (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st))))⌝ ∗
    latestDurH γ i rc X.lat svs X.pend X.dp ∗ tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ ⌜recPre X⌝ ∗
    ∃ m : Img, imgQ γ i m)

/-- **The dead state's `RecOk` prefix clause** (`recPre`, kept by `deadCoreH`): the premise `hcont` of
`rst_vacant`. -/
theorem deadCoreH_hcont (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) :
    deadCoreH γ i rc X svs ⊢ ⌜X.dp = none → ∀ k e, X.A.m.lookup k = some e → k ≤ latIdx X.lat →
      ∃ e', X.A.m.lookup (latIdx X.lat) = some e'⌝ ∗ deadCoreH γ i rc X svs := by
  iintro Hc
  unfold deadCoreH
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp, %Hr, Him⟩
  iframe
  isplitl []
  · ipureintro; exact Hr
  ipureintro; exact ⟨Hp, Hr⟩

/-- `deadCoreH` does not read `rc.fx`. -/
theorem deadCoreH_fx (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) (b : Bool) :
    deadCoreH γ i rc X svs ⊢ deadCoreH γ i { rc with fx := b } X svs := .rfl

/-- `latestOk` with the latest's slice holding `svs`: `latestOkH`. -/
theorem latestOk_toH (rc : RCtx GF) (lat : SnapLatest) (svs : List github_com.hashicorp.raft.Server) :
    latestOk γ rc lat ∗ latSrvs lat svs ⊢ latestOkH γ rc lat svs := by
  rcases lat with _ | ⟨m, b⟩
  · iintro -; unfold latestOkH; itrivial
  · unfold latestOk latSrvs latestOkH
    iintro ⟨⟨He, Hp, ⟨%ss, Hcv, Hsc⟩, %hm⟩, #Hl⟩
    unfold cfgVal
    icases Hcv with ⟨#Hs, %hss⟩
    ihave %hq := ownSlice_agree _ _ _ _ _ $$ Hs Hl
    subst hq
    dsimp only
    iframe He Hp Hsc
    isplitl []
    · ipureintro; exact hss
    · ipureintro; exact hm

/-- **`deadCore` to its heap-free form**, with the latest's servers. -/
theorem deadCore_toH (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server)
    (hfx : rc.fx = true) (hrp : recPre X) :
    deadCore γ rc i X ∗ latSrvs X.lat svs ⊢ deadCoreH γ i rc X svs := by
  iintro ⟨Hc, #Hl⟩
  unfold deadCore deadCoreH latestDur latestDurH
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, ⟨Hok, Hbr⟩, Htp, Hdp, Him⟩
  ihave Hok := latestOk_toH γ rc X.lat svs $$ [Hok Hl]
  · iframe Hok Hl
  iframe
  rw [hfx] at Hp
  ipureintro; exact ⟨Hp, hrp⟩

/-- **`latestOkH` back to `latestOk`** at a latest `lat'` equivalent to `lat` (the new generation's slice). -/
theorem latestOkH_lat (rc : RCtx GF) (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server) :
    latestOkH γ rc lat svs ∗ latEquiv lat lat' svs ⊢ latestOk γ rc lat' := by
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩
  · iintro -; unfold latestOk; itrivial
  · unfold latEquiv; iintro ⟨-, H⟩; iexfalso; iexact H
  · unfold latEquiv; iintro ⟨-, H⟩; iexfalso; iexact H
  · unfold latEquiv latestOkH latestOk
    iintro ⟨⟨He, Hp, ⟨%hss, Hsc⟩, %hm⟩, ⟨%hq, #Hl'⟩⟩
    obtain ⟨rfl, hv, hid, hidx, hterm, hpeers, hci, hsize⟩ := hq
    dsimp only
    rw [hidx, hterm, hci, hv, hsize, hpeers]
    iframe He Hp
    isplitl [Hsc]
    · iexists svs; unfold cfgVal; iframe Hsc Hl'; ipureintro; exact hss
    · ipureintro; exact hm

/-- `latEquiv`'s pure facts. -/
theorem latEquiv_pure (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server) :
    latEquiv (GF := GF) lat lat' svs ⊢ ⌜(lat = none ∧ lat' = none) ∨
      ∃ m b m', lat = some (m, b) ∧ lat' = some (m', b) ∧ metaEquiv m m'⌝ := by
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩
  · iintro -; ipureintro; exact Or.inl ⟨rfl, rfl⟩
  · unfold latEquiv; iintro H; iexfalso; iexact H
  · unfold latEquiv; iintro H; iexfalso; iexact H
  · unfold latEquiv
    iintro ⟨%hq, -⟩
    ipureintro
    obtain ⟨rfl, he⟩ := hq
    exact Or.inr ⟨m, b', m', rfl, rfl, he⟩

/-- The new view's slice: its servers, and `latEquiv` of it with itself. -/
theorem latEquiv_self (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server) :
    latEquiv (GF := GF) lat lat' svs ⊢ latSrvs lat' svs ∗ latEquiv lat' lat' svs := by
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩
  · iintro -; unfold latSrvs latEquiv; isplitl [] <;> itrivial
  · unfold latEquiv; iintro H; iexfalso; iexact H
  · unfold latEquiv; iintro H; iexfalso; iexact H
  · unfold latEquiv latSrvs
    iintro ⟨-, #Hl⟩
    dsimp only
    iframe Hl
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The heap-free dead state back to `deadCore`** in the new generation, at the snapshot store's view `lat'`
(equivalent to the dead state's latest, its slice holding the same servers). -/
theorem deadCoreH_lat (rc : RCtx GF) (X : SrvDur) (lat' : SnapLatest)
    (svs : List github_com.hashicorp.raft.Server) :
    deadCoreH γ i rc X svs ∗ latEquiv X.lat lat' svs ⊢ deadCore γ rc i { X with lat := lat' } := by
  obtain ⟨s, A, lo, c, D, tp, lat, pend, dp⟩ := X
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩
  · iintro ⟨Hc, -⟩
    unfold deadCoreH deadCore latestDurH latestDur
    icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, ⟨-, Hbr⟩, Htp, Hdp, -, Him⟩
    dsimp only at Hp ⊢
    iframe Ho Hdv Hlc Htc Hcc Htp Hdp Hbr Him
    isplitl []
    · ipureintro; exact ⟨logOk_of_true Hp.1, Hp.2⟩
    unfold latestOk; itrivial
  · unfold latEquiv; iintro ⟨-, H⟩; iexfalso; iexact H
  · unfold latEquiv; iintro ⟨-, H⟩; iexfalso; iexact H
  · iintro ⟨Hc, #He⟩
    ihave Hok' : latestOkH γ rc (some (m, b)) svs -∗ latestOk γ rc (some (m', b')) $$ [He]
    · iintro Hok; iapply latestOkH_lat γ rc (some (m, b)) (some (m', b')) svs; iframe Hok He
    unfold latEquiv
    icases He with ⟨%hq, -⟩
    obtain ⟨rfl, hv, hid, hidx, hterm, hpeers, hci', hsize⟩ := hq
    unfold deadCoreH deadCore latestDurH latestDur
    icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, ⟨Hok, Hbr⟩, Htp, Hdp, -, Him⟩
    ihave Hok := Hok' $$ Hok
    dsimp only at Hp ⊢
    iframe Ho Hdv Hlc Htc Hcc Htp Hdp Hok Him
    obtain ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
    isplitl []
    · ipureintro
      refine ⟨logOk_of_true hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, by simp only [latIdxD] at hll ⊢; rw [hidx]; exact hll⟩,
        hcd, hq5a, fun d hd => ?_⟩⟩
      obtain ⟨m0, b0, h, h1, h2⟩ := hq5b d hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m', b', rfl, by rw [hidx]; exact h1, by rw [hterm]; exact h2⟩
    rcases pend with _ | ⟨x, st, id⟩
    · dsimp only
      icases Hbr with (%hn | ⟨%m0, %b0, %h, Hb⟩)
      · cases hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        iright
        iexists m', b'
        isplitl []
        · ipureintro; rfl
        rw [hidx, hterm]
        iexact Hb
    · dsimp only
      icases Hbr with ⟨%m0, %b0, %a, %h, Hsf, Ha⟩
      obtain ⟨h, h1, h2, h3, h4⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      iexists m', b', a
      iframe Hsf Ha
      ipureintro
      exact ⟨rfl, by rw [hid]; exact h1, by rw [hidx]; exact h2, by rw [hterm]; exact h3, h4⟩

/-- The next generation's local ghost state at this generation's Go context (`rsrvPc`'s `atCtx`). -/
abbrev nextL (L' : GooseLocalGS GF) : GooseLocalGS GF :=
  { L' with goose_go_local_context := hG.goose_localGS.goose_go_local_context }

/-- **The heap-free dead state at the next generation's heap** (same Go context). -/
theorem deadCoreH_gen (L' : GooseLocalGS GF) (rc : RCtx GF) (X : SrvDur)
    (svs : List github_com.hashicorp.raft.Server) :
    deadCoreH γ i rc X svs ⊢ deadCoreH (hG := ⟨hG.goose_globalGS, nextL L'⟩) γ i rc X svs := by
  with_unfolding_all exact .rfl

end deadH

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
