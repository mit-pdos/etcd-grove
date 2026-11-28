/-
(hraft_robust lo) **What `logOk`'s `fx` clause gives a restart** (a defs module): with the log store's exact
`FirstIndex` (`rc.fx`), every stored key is at least `lo` (`logOk`), so the dead crash state has `RecOk`'s
prefix clause (a stored key at or below the latest snapshot's index means that index is stored too): the store
holds every entry of the log from `lo` on, `lo ≤ latIdx + 1`, and, with no discard pending, the latest
snapshot's index is durable (`latestDur`), so within the log.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Crash
public import Dsverify.Proof.github_com.hashicorp.raft.NewRaftRec

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

section logOkLemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

variable (γ : GNames) (rc : RCtx GF) (i : SID)

/-- With no discard pending, the latest snapshot's index is durable (`latestDur`: its `durLb`, or, an install
pending, the pending record's index, at most the durable prefix). -/
theorem latestDur_latDur (L : RLog) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString))
    (dp : Option DiscPend) (q : Qp) (d : Nat)
    (hpd : ∀ x st id, pend = some (x, st, id) → (∃ ℓ, dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch L x st ∧ x ≤ d)) :
    durView γ i q d ∗ latestDur γ rc i lat pend dp ⊢
      durView γ i q d ∗ latestDur γ rc i lat pend dp ∗ ⌜dp = none → latIdxD lat ≤ d⌝ := by
  iintro ⟨Hdv, Hld⟩
  rcases pend with _ | ⟨x, st, id⟩
  · rcases lat with _ | ⟨m, b⟩
    · iframe; ipureintro; intro _; simp [latIdxD]
    · unfold latestDur
      icases Hld with ⟨Hok, (%Hn | ⟨%m', %b', %Hmb, (⟨#Hd, %Hdn⟩ | ⟨#Hsf, %Hdp, Ha⟩)⟩)⟩
      · cases Hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at Hmb
        obtain ⟨rfl, rfl⟩ := Hmb
        ihave %hle := gprot.durView_lb γ i q d _ $$ [Hdv Hd]
        · iframe #; try iframe
        iframe
        isplitl []
        · iright; iexists m, b; isplitr; · ipureintro; rfl
          ileft; iframe #; ipureintro; exact Hdn
        ipureintro; intro _; simp only [latIdxD]; exact hle
      · iframe
        isplitl [Ha]
        · iright; iexists m', b'; isplitr; · ipureintro; exact Hmb
          iright; iframe #; isplitr; · ipureintro; exact Hdp
          iexact Ha
        ipureintro; intro h; obtain ⟨ℓ, h'⟩ := Hdp; rw [h] at h'; cases h'
  · unfold latestDur
    icases Hld with ⟨Hok, ⟨%m, %b, %a, %Hm, Hsf, Ha⟩⟩
    iframe
    isplitl [Hsf Ha]
    · iexists m, b, a; iframe; ipureintro; exact Hm
    ipureintro
    intro h
    obtain ⟨hl, -, hi, -, -⟩ := Hm
    rcases hpd x st id rfl with ⟨ℓ, h'⟩ | ⟨-, hx⟩
    · rw [h] at h'; cases h'
    · subst hl; simp only [latIdxD]; omega

/-- The pure core of `RecOk`'s prefix clause: from `logOk` with `fx`, `lo ≤ latIdx + 1` and `latIdx ≤ |L|`. -/
theorem logOk_recPrefix (A : LogAbs) (L : RLog) (lo x : Nat) (h : logOk true A L lo)
    (hlo : lo ≤ x + 1) (hx : x ≤ L.length) :
    ∀ k e, A.m.lookup k = some e → k ≤ x → ∃ e', A.m.lookup x = some e' := by
  intro k e hk hkx
  obtain ⟨h1, h2, h3⟩ := h
  have hk1 := (proto.ent_le_length (h1 k e hk)).1
  have hlok := h3 rfl k e hk
  obtain ⟨e', he'⟩ := proto.ent_isSome L x (by omega) hx
  exact ⟨e', by rw [h2 x (by omega) hx]; exact he'⟩

/-- (hraft_robust lo, for r6's restart: `RecOk`'s clause `X.dp = none → ∀ k e, … k ≤ latIdx X.lat → …`) **The
dead crash state has `RecOk`'s prefix clause**, with the log store's exact `FirstIndex` (`rc.fx`). -/
theorem deadCore_recPrefix {E : CoPset} (hE : ↑gprotN ⊆ E) (X : SrvDur) (hfx : rc.fx = true) :
    Inv γ ∗ deadCore γ rc i X ⊢ |={E}=> deadCore γ rc i X ∗
      ⌜X.dp = none → ∀ k e, X.A.m.lookup k = some e → k ≤ latIdx X.lat →
        ∃ e', X.A.m.lookup (latIdx X.lat) = some e'⌝ := by
  iintro ⟨#HI, Hc⟩
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
  ihave ⟨Hdv, Hlat, %hld⟩ := latestDur_latDur γ rc i X.s.log X.lat X.pend X.dp _ X.s.dur.1
    Hp.2.2.2.2.2.1.2.1 $$ [Hdv Hlat]
  · iframe
  imod (gprot.srvOwn_facts γ _ hE i X.s) $$ [HI Ho] with ⟨Ho, -, %hf⟩
  · iframe #; try iframe
  imodintro
  isplitl [Ho Hdv Hlc Htc Hcc Hlat Htp Hdp]
  · iunfold deadCore; iframe; ipureintro; exact Hp
  ipureintro
  intro hdp
  have hlog := Hp.1
  rw [hfx] at hlog
  have hll : X.lo ≤ latIdxD X.lat + 1 := Hp.2.2.2.2.2.1.2.2
  have hx := hld hdp
  have hdl := hf.2.1
  have heq : latIdx X.lat = latIdxD X.lat := by rcases X.lat with _ | ⟨m, b⟩ <;> rfl
  rw [heq]
  exact logOk_recPrefix X.A X.s.log X.lo (latIdxD X.lat) hlog hll (by omega)

end logOkLemmas

end github_com.hashicorp.raft

end Perennial
