/-
Lean-first (no Rocq counterpart).

# k8s-dist K10: the `PendD` invariant (the far history and lintest's, modulo lintest's pending writes)

K10-0's §2 (`/shared/tmp/k10/DESIGN-K10-0.md`; `notes/k8s-dist-k10.md`). On the shared cluster the store's
history has two copies of `pMF`'s state: the far one, `kStateD`'s (stepped at each firing of the server's
update), and lintest's, `pendDLib` (its `libState`, stepped at each client's commit). The invariant
`pendCtxD` (namespace `pendDN`) holds one half of each, with the map `M` of lintest's pending writes (those
whose client committed with no answer while the server has not fired them), related by `PendRel`'s
`FRel (pendInsD M)` (`PendDOk`).

- pure: `PendDOk` and one lemma per row of the design's step table: the answered firing that commits both
  sides (`PendDOk.fire`, L1), a non-write's other firing (`PendDOk.read_far`, L2), a pending write's late
  firing (`PendDOk.land`, L3), a client's commit with no answer (`PendDOk.commitW`/`commitR`, L4);
- ghost: `pendD_alloc`, and the same steps on the invariant's contents (`pendD_fire_commit`,
  `pendDBody_intro` for L2, `pendD_fire_land`, `pendD_commitW`, `pendD_commitR`), each closing `pendDBody`;
- masks: `pendDE` (`drvED ∪ pendDN`, the `E` of `RunStore.spec`), `lintestN_pendDE`, `pendDE_sub`.
- the store's slot update `storeUpdD` (DESIGN §2's `storeSvc.upd`: no commit, landing, commit) over
  lintest's update `linAUD`, and the client's choice `pendD_choice` (`Do.spec_svc`'s choice form).

The statement is the design's, with the history halves kept inside `kStateD` and `pendDLib` (each holds its
history and run) instead of spelled out.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.PendRel
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreFire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

/-! ## Pure part -/

section go
variable [GooseExts]

/-- lintest's pending writes (in some order). -/
def pendInsD (M : GMap Nat Input) : List Input := M.toList.map Prod.snd

theorem pendInsD_insert (M : GMap Nat Input) (n : Nat) (i : Input) (h : M !! n = none) :
    (pendInsD (GMap.insert n i M)).Perm (i :: pendInsD M) := by
  unfold pendInsD
  have hp := Iris.Std.LawfulFiniteMap.toList_insert (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

theorem pendInsD_delete (M : GMap Nat Input) (n : Nat) (i : Input) (h : M !! n = some i) :
    (pendInsD M).Perm (i :: pendInsD (GMap.delete n M)) := by
  unfold pendInsD
  have hp := Iris.Std.LawfulFiniteMap.toList_delete (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

theorem pendInsD_empty : pendInsD (∅ : GMap Nat Input) = [] := by
  simp [pendInsD]

theorem liftP_nil (c : GCfg) : liftP [] c = c := by
  cases c; simp [liftP]

/-- The relation does not depend on the pending writes' order (lintest's state is closed). -/
theorem FRel.perm {h0 : HSt} {P P' : List Input} {Sf Sl : linkv.PSet HSt Input} (hR : FRel P Sf Sl)
    (hP : P.Perm P') (hSl : FClosed h0 Sl) : FRel P' Sf Sl :=
  fun c hc hw => hSl.pend (hR c hc hw) hw (.perm (liftP P c) (c.pend ++ P') (hP.symm.append_left c.pend))

/-- Every state of a run of `pMF` from its start is closed under silent steps. -/
theorem runF_closed {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)} :
    ∀ (l : List α) (S0 S : linkv.PSet HSt Input), FClosed h0 S0 → run (pMF h0 dec) S0 l = some S →
      FClosed h0 S
  | [], S0, S, h0c, h => by
    simp only [run, Option.some.injEq] at h
    subst h; exact h0c
  | a :: l, S0, S, _, h => by
    simp only [run] at h
    split at h
    · next S1 hs =>
      cases hd : dec a with
      | none => simp [pMF, hd] at hs
      | some xa =>
        rw [pMF_step h0 dec S0 a xa.1 xa.2 hd] at hs
        exact runF_closed l S1 S (pSeqF_step_closed hs) h
    · cases h

/-- **The invariant's relation**: the far state and lintest's, modulo lintest's pending writes `M` (fresh
from `nx` on, all writes); the far state has a configuration that does not wrap (L4 (c)). -/
structure PendDOk (Sf Sl : linkv.PSet HSt Input) (M : GMap Nat Input) (nx : Nat) : Prop where
  rel : FRel (pendInsD M) Sf Sl
  live : ∃ c, Sf c ∧ NoWrap c
  fresh : ∀ n, nx ≤ n → M !! n = none
  writes : ∀ n i, M !! n = some i → isWriteL i = true

/-- Allocation: both histories empty, nothing pending. -/
theorem PendDOk.init (h0 : HSt) (hw : NoWrap (⟨h0, []⟩ : GCfg)) :
    PendDOk (fInit h0) (fInit h0) ∅ 0 where
  rel := fun c hc _ => by rw [pendInsD_empty, liftP_nil]; exact hc
  live := ⟨⟨h0, []⟩, .refl _, hw⟩
  fresh := fun n _ => GMap.lookup_empty n
  writes := fun n i h => by rw [GMap.lookup_empty] at h; cases h

/-- **L1**: an answered firing that commits lintest with the same operation (the far side's next state
having a configuration that does not wrap: Serve's post). -/
theorem PendDOk.fire {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {Sf Sl Sf' : linkv.PSet HSt Input} {M : GMap Nat Input} {nx : Nat} {v : α}
    (hOk : PendDOk Sf Sl M nx) (h : (pMF h0 dec).step Sf v = some Sf')
    (hlive : ∃ c, Sf' c ∧ NoWrap c) :
    ∃ Sl', (pMF h0 dec).step Sl v = some Sl' ∧ PendDOk Sf' Sl' M nx := by
  obtain ⟨Sl', hs, hR⟩ := hOk.rel.pMF_step h
  exact ⟨Sl', hs, ⟨hR, hlive, hOk.fresh, hOk.writes⟩⟩

/-- **L2**: a non-write's firing on the far side alone (a read's other attempt, or a read whose client
already committed). -/
theorem PendDOk.read_far {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {Sf Sl Sf' : linkv.PSet HSt Input} {M : GMap Nat Input} {nx : Nat} {v : α} {x : Input}
    {a : linkv.Ans Output} (hOk : PendDOk Sf Sl M nx) (hd : dec v = some (x, a))
    (hw : isWriteL x = false) (hSf : FClosed h0 Sf) (h : (pMF h0 dec).step Sf v = some Sf')
    (hlive : ∃ c, Sf' c ∧ NoWrap c) : PendDOk Sf' Sl M nx := by
  rw [pMF_step h0 dec Sf v x a hd] at h
  exact ⟨hOk.rel.read_far_step hw hSf h, hlive, hOk.fresh, hOk.writes⟩

/-- **L3**: the far firing of lintest's pending write `n` takes it out of `M`. -/
theorem PendDOk.land {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {Sf Sl Sf' : linkv.PSet HSt Input} {M : GMap Nat Input} {nx n : Nat} {v : α} {i : Input}
    {a : linkv.Ans Output} (hOk : PendDOk Sf Sl M nx) (hn : M !! n = some i) (hd : dec v = some (i, a))
    (hSl : FClosed h0 Sl) (h : (pMF h0 dec).step Sf v = some Sf') (hlive : ∃ c, Sf' c ∧ NoWrap c) :
    PendDOk Sf' Sl (GMap.delete n M) nx := by
  rw [pMF_step h0 dec Sf v i a hd] at h
  refine ⟨hOk.rel.land_step (hOk.writes n i hn) (pendInsD_delete M n i hn) hSl h, hlive, ?_, ?_⟩
  · intro k hk
    by_cases e : n = k
    · subst e; exact GMap.lookup_delete M n
    · rw [GMap.lookup_delete_ne M e]; exact hOk.fresh k hk
  · intro k j hk
    by_cases e : n = k
    · subst e; rw [GMap.lookup_delete] at hk; cases hk
    · rw [GMap.lookup_delete_ne M e] at hk; exact hOk.writes k j hk

/-- **L4 (a), (c)**: a write's client commits lintest with an error (no answer will come): lintest's step
is defined, and the write is pending under `nx`. -/
theorem PendDOk.commitW {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {Sf Sl : linkv.PSet HSt Input} {M : GMap Nat Input} {nx : Nat} {v : α} {i : Input}
    (hOk : PendDOk Sf Sl M nx) (hw : isWriteL i = true) (hd : dec v = some (i, .err)) :
    (pMF h0 dec).step Sl v = some (fpost h0 Sl i .err) ∧
      PendDOk Sf (fpost h0 Sl i .err) (GMap.insert nx i M) (nx + 1) := by
  rw [pMF_step h0 dec Sl v i .err hd]
  obtain ⟨hs, hR⟩ := hOk.rel.commitW_step (h0 := h0) hw hOk.live
  refine ⟨hs, hR.perm (pendInsD_insert M nx i (hOk.fresh nx (Nat.le_refl _))).symm
    (fpost_closed h0 Sl i .err), hOk.live, ?_, ?_⟩
  · intro k hk
    rw [GMap.lookup_insert_ne M i (by omega : nx ≠ k)]
    exact hOk.fresh k (by omega)
  · intro k j hk
    by_cases e : nx = k
    · subst e; rw [GMap.lookup_insert] at hk; cases hk; exact hw
    · rw [GMap.lookup_insert_ne M i e] at hk; exact hOk.writes k j hk

/-- **L4 (b), (c)**: a read's client commits lintest by a step that keeps every configuration. -/
theorem PendDOk.commitR {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {Sf Sl : linkv.PSet HSt Input} {M : GMap Nat Input} {nx : Nat} {v : α} {x : Input}
    {a : linkv.Ans Output} (hOk : PendDOk Sf Sl M nx) (hx : ∀ c, linkv.PStep (kSpec h0) c x a c)
    (hd : dec v = some (x, a)) :
    (pMF h0 dec).step Sl v = some (fpost h0 Sl x a) ∧ PendDOk Sf (fpost h0 Sl x a) M nx := by
  rw [pMF_step h0 dec Sl v x a hd]
  obtain ⟨hs, hR⟩ := hOk.rel.commitR_step hx hOk.live
  exact ⟨hs, hR, hOk.live, hOk.fresh, hOk.writes⟩

end go

/-! ## The invariant -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The invariant's namespace. -/
def pendDN : Namespace := nroot .@ "k8sdist_pend"

/-- **The mask of lintest's linearization point on the shared cluster** (`RunStore.spec`'s `E`): the
server's and the store's (`drvED`) and the invariant's. -/
def pendDE : CoPset := drvED ∪ ↑pendDN

theorem lintestN_pendDE : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ pendDE := by
  intro p hp
  simp only [pendDE, drvED, drvE, Std.LawfulSet.mem_diff, Std.LawfulSet.mem_union]
  refine ⟨CoPset.mem_full, ?_⟩
  rintro (((((h | h) | h) | h) | h) | h) <;> exact ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩

/-- A firing inside lintest's update (mask `⊤ \ pendDE`) may open the invariant. -/
theorem pendDE_sub : ⊤ \ pendDE ⊆ (⊤ \ drvED) \ ↑pendDN := by
  intro p hp
  simp only [pendDE, Std.LawfulSet.mem_diff, Std.LawfulSet.mem_union] at hp ⊢
  exact ⟨⟨hp.1, fun h => hp.2 (Or.inl h)⟩, fun h => hp.2 (Or.inr h)⟩

/-- **lintest's abstract state** (its `libState`): half of the history `γl`, with its run. -/
def pendDLib (γl : GName) (g0 : HSt) (S : linkv.PSet HSt Input) : IProp GF :=
  iprop(∃ hl : List OpV, ghostVar γl (1 : Qp).half hl ∗ ⌜run (pMF g0 decOp) (fInit g0) hl = some S⌝)

/-- The invariant's contents: the far state's half (the half of `kStateD` Serve's update takes), lintest's
half, the pending writes' map, related by `PendDOk`. -/
def pendDBody (γ : KNames) (γl γp : GName) (g0 : HSt) : IProp GF :=
  iprop(∃ (Sf Sl : linkv.PSet HSt Input) (M : GMap Nat Input) (nx : Nat),
    kStateD γ g0 Sf ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ∗ ⌜PendDOk Sf Sl M nx⌝)

instance pendDBody_timeless (γ : KNames) (γl γp : GName) (g0 : HSt) :
    Timeless (pendDBody (GF := GF) γ γl γp g0) := by
  unfold pendDBody kStateD pendDLib; infer_instance

/-- **The invariant**. -/
def pendCtxD (γ : KNames) (γl γp : GName) (g0 : HSt) : IProp GF :=
  iprop(inv pendDN (pendDBody γ γl γp g0))

instance pendCtxD_persistent (γ : KNames) (γl γp : GName) (g0 : HSt) :
    Persistent (pendCtxD (GF := GF) γ γl γp g0) := by
  unfold pendCtxD; infer_instance

/-- **A pending write's token** (exclusive): the write `i`, committed by its client with no answer, pending
under `n`. -/
def pendTokD (γp : GName) (n : Nat) (i : Input) : IProp GF :=
  ghostMapElem γp n (DFrac.own 1) i

theorem kStateD_closed (γ : KNames) (g0 : HSt) (S : linkv.PSet HSt Input) :
    kStateD (GF := GF) γ g0 S ⊢ kStateD γ g0 S ∗ ⌜FClosed g0 S⌝ := by
  iintro H
  iunfold kStateD at H
  icases H with ⟨%h, Hh, %Hr⟩
  isplitl [Hh]
  · iunfold kStateD; iexists h; iframe Hh; ipureintro; exact Hr
  · ipureintro; exact runF_closed h _ S (fInit_closed g0) Hr

theorem pendDLib_closed (γl : GName) (g0 : HSt) (S : linkv.PSet HSt Input) :
    pendDLib (GF := GF) γl g0 S ⊢ pendDLib γl g0 S ∗ ⌜FClosed g0 S⌝ := by
  iintro H
  iunfold pendDLib at H
  icases H with ⟨%h, Hh, %Hr⟩
  isplitl [Hh]
  · iunfold pendDLib; iexists h; iframe Hh; ipureintro; exact Hr
  · ipureintro; exact runF_closed h _ S (fInit_closed g0) Hr

/-- lintest's two halves agree, and step together. -/
theorem pendDLib_step (γl : GName) (g0 : HSt) (S S0 S' : linkv.PSet HSt Input) (v : OpV)
    (hst : (pMF g0 decOp).step S v = some S') :
    ⊢ pendDLib (GF := GF) γl g0 S -∗ pendDLib γl g0 S0 ==∗
      ⌜S0 = S⌝ ∗ pendDLib γl g0 S' ∗ pendDLib γl g0 S' := by
  iintro H1 H2
  iunfold pendDLib at H1
  iunfold pendDLib at H2
  icases H1 with ⟨%h1, Hh1, %Hr1⟩
  icases H2 with ⟨%h2, Hh2, %Hr2⟩
  ihave %Heq := ghostVar_agree γl h1 (1 : Qp).half h2 (1 : Qp).half $$ Hh1 Hh2
  subst Heq
  have HS : S0 = S := Option.some.inj (Hr2.symm.trans Hr1)
  have Hr' := runF_snoc g0 h1 S S' v Hr1 hst
  imod ghostVar_update_halves (h1 ++ [v]) γl h1 h1 $$ Hh1 Hh2 with ⟨Hh1, Hh2⟩
  imodintro
  isplitl []
  · ipureintro; exact HS
  isplitl [Hh1]
  · iunfold pendDLib; iexists _; iframe Hh1; ipureintro; exact Hr'
  · iunfold pendDLib; iexists _; iframe Hh2; ipureintro; exact Hr'

/-- **Allocation** (the store's seed): from the far half at the start, the invariant and lintest's
`libState` at the start. -/
theorem pendD_alloc (γ : KNames) (g0 : HSt) (hw : NoWrap (⟨g0, []⟩ : GCfg)) (Em : CoPset) :
    kStateD (GF := GF) γ g0 (fInit g0) ⊢
      |={Em}=> ∃ γl γp : GName, pendCtxD γ γl γp g0 ∗ pendDLib γl g0 (fInit g0) := by
  iintro Hf
  imod ghostVar_alloc (GF := GF) ([] : List OpV) with ⟨%γl, Hl⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Input) with ⟨%γp, Hp⟩
  icases (ghostVar_split_half γl 1 ([] : List OpV)).1 $$ Hl with ⟨Hl1, Hl2⟩
  imod inv_alloc pendDN Em (pendDBody (GF := GF) γ γl γp g0) $$ [Hf Hl1 Hp] with #Hinv
  · inext
    iunfold pendDBody
    iexists fInit g0, fInit g0, ∅, 0
    iframe Hf Hp
    isplitl [Hl1]
    · iunfold pendDLib; iexists []; iframe Hl1; ipureintro; rfl
    · ipureintro; exact PendDOk.init g0 hw
  imodintro
  iexists γl, γp
  iunfold pendCtxD
  iframe Hinv
  iunfold pendDLib
  iexists []
  iframe Hl2
  ipureintro; rfl

/-- Closing the invariant (L2 is this with `PendDOk.read_far`: the far state moves alone). -/
theorem pendDBody_intro (γ : KNames) (γl γp : GName) (g0 : HSt) (Sf Sl : linkv.PSet HSt Input)
    (M : GMap Nat Input) (nx : Nat) (hOk : PendDOk Sf Sl M nx) :
    kStateD (GF := GF) γ g0 Sf ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ⊢ pendDBody γ γl γp g0 := by
  iintro ⟨Hf, Hl, HM⟩
  iunfold pendDBody
  iexists Sf, Sl, M, nx
  iframe
  ipureintro; exact hOk

/-- **L1 on the invariant**: Serve's update moved the far half to `Sf'` at the answered attempt's firing;
lintest's update (its `libState` at `S0`) commits with the same operation. -/
theorem pendD_fire_commit (γ : KNames) (γl γp : GName) (g0 : HSt) {Sf Sl Sf' S0 : linkv.PSet HSt Input}
    {M : GMap Nat Input} {nx : Nat} {v : OpV} (hOk : PendDOk Sf Sl M nx)
    (hst : (pMF g0 decOp).step Sf v = some Sf') (hlive : ∃ c, Sf' c ∧ NoWrap c) :
    kStateD (GF := GF) γ g0 Sf' ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ∗ pendDLib γl g0 S0 ⊢
      |==> ∃ S', ⌜(pMF g0 decOp).step S0 v = some S'⌝ ∗ pendDLib γl g0 S' ∗ pendDBody γ γl γp g0 := by
  obtain ⟨Sl', hs, hOk'⟩ := hOk.fire hst hlive
  iintro ⟨Hf, Hl, HM, H0⟩
  imod (pendDLib_step γl g0 Sl S0 Sl' v hs) $$ Hl H0 with ⟨%HS, Hl, H0⟩
  subst HS
  imodintro
  iexists Sl'
  isplitl []
  · ipureintro; exact hs
  isplitl [H0]
  · iexact H0
  iapply pendDBody_intro γ γl γp g0 Sf' Sl' M nx hOk'
  iframe

/-- **L3 on the invariant**: the late firing of the pending write `n` (its token consumed). -/
theorem pendD_fire_land (γ : KNames) (γl γp : GName) (g0 : HSt) {Sf Sl Sf' : linkv.PSet HSt Input}
    {M : GMap Nat Input} {nx n : Nat} {v : OpV} {i : Input} {a : linkv.Ans Output}
    (hOk : PendDOk Sf Sl M nx) (hd : decOp v = some (i, a)) (hSl : FClosed g0 Sl)
    (hst : (pMF g0 decOp).step Sf v = some Sf') (hlive : ∃ c, Sf' c ∧ NoWrap c) :
    kStateD (GF := GF) γ g0 Sf' ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ∗ pendTokD γp n i ⊢
      |==> pendDBody γ γl γp g0 := by
  iintro ⟨Hf, Hl, HM, Htok⟩
  iunfold pendTokD at Htok
  ihave %Hn := ghost_map_lookup $$ HM Htok
  imod ghost_map_delete $$ HM Htok with HM
  imodintro
  iapply pendDBody_intro γ γl γp g0 Sf' Sl _ nx (hOk.land Hn hd hSl hst hlive)
  iframe

/-- **L2 on the invariant**: a read's far firing (no commit), lintest's half unchanged. -/
theorem pendD_fire_read (γ : KNames) (γl γp : GName) (g0 : HSt) {Sf Sl Sf' : linkv.PSet HSt Input}
    {M : GMap Nat Input} {nx : Nat} {v : OpV} {i : Input} {a : linkv.Ans Output}
    (hOk : PendDOk Sf Sl M nx) (hd : decOp v = some (i, a)) (hw : isWriteL i = false) (hSf : FClosed g0 Sf)
    (hst : (pMF g0 decOp).step Sf v = some Sf') (hlive : ∃ c, Sf' c ∧ NoWrap c) :
    kStateD (GF := GF) γ g0 Sf' ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ⊢ pendDBody γ γl γp g0 := by
  iintro ⟨Hf, Hl, HM⟩
  iapply pendDBody_intro γ γl γp g0 Sf' Sl M nx (hOk.read_far hd hw hSf hst hlive)
  iframe

/-- **L4 (a) on the invariant**: a write's client commits lintest with an error (no answer will come),
minting the pending write's token. -/
theorem pendD_commitW (γ : KNames) (γl γp : GName) (g0 : HSt) {Sf Sl S0 : linkv.PSet HSt Input}
    {M : GMap Nat Input} {nx : Nat} {v : OpV} {i : Input} (hOk : PendDOk Sf Sl M nx)
    (hw : isWriteL i = true) (hd : decOp v = some (i, .err)) :
    kStateD (GF := GF) γ g0 Sf ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ∗ pendDLib γl g0 S0 ⊢
      |==> ∃ S', ⌜(pMF g0 decOp).step S0 v = some S'⌝ ∗ pendDLib γl g0 S' ∗ pendTokD γp nx i ∗
        pendDBody γ γl γp g0 := by
  obtain ⟨hs, hOk'⟩ := hOk.commitW (h0 := g0) hw hd
  iintro ⟨Hf, Hl, HM, H0⟩
  imod (pendDLib_step γl g0 Sl S0 _ v hs) $$ Hl H0 with ⟨%HS, Hl, H0⟩
  subst HS
  imod ghost_map_insert nx i (hOk.fresh nx (Nat.le_refl _)) $$ HM with ⟨HM, Htok⟩
  imodintro
  iexists _
  isplitl []
  · ipureintro; exact hs
  isplitl [H0]
  · iexact H0
  isplitl [Htok]
  · iunfold pendTokD; iexact Htok
  iapply pendDBody_intro γ γl γp g0 Sf _ _ (nx + 1) hOk'
  iframe

/-- **L4 (b) on the invariant**: a read's client commits lintest by a step that keeps every
configuration. -/
theorem pendD_commitR (γ : KNames) (γl γp : GName) (g0 : HSt) {Sf Sl S0 : linkv.PSet HSt Input}
    {M : GMap Nat Input} {nx : Nat} {v : OpV} {x : Input} {a : linkv.Ans Output}
    (hOk : PendDOk Sf Sl M nx) (hx : ∀ c, linkv.PStep (kSpec g0) c x a c) (hd : decOp v = some (x, a)) :
    kStateD (GF := GF) γ g0 Sf ∗ pendDLib γl g0 Sl ∗ ghostMapAuth γp 1 M ∗ pendDLib γl g0 S0 ⊢
      |==> ∃ S', ⌜(pMF g0 decOp).step S0 v = some S'⌝ ∗ pendDLib γl g0 S' ∗ pendDBody γ γl γp g0 := by
  obtain ⟨hs, hOk'⟩ := hOk.commitR hx hd
  iintro ⟨Hf, Hl, HM, H0⟩
  imod (pendDLib_step γl g0 Sl S0 _ v hs) $$ Hl H0 with ⟨%HS, Hl, H0⟩
  subst HS
  imodintro
  iexists _
  isplitl []
  · ipureintro; exact hs
  isplitl [H0]
  · iexact H0
  iapply pendDBody_intro γ γl γp g0 Sf _ M nx hOk'
  iframe

/-! ## The store's slot update and the client's choice (DESIGN-K10-0 §2, "`storeSvc.upd` sketch") -/

/-- lintest's linearization point for the input `x` over `pendDLib` (its atomic triple's update, the `▷`
stripped), with mask `pendDE`; `K o` is what committing with `o` gives (as `remote`'s `linAU`). -/
def linAUD (γl : GName) (g0 : HSt) (x : GoInterface) (K : GoInterface → IProp GF) : IProp GF :=
  iprop(|={⊤ \ pendDE, ∅}=> ∃ S, pendDLib γl g0 S ∗ ∀ S' o,
    (pendDLib γl g0 S' ∗ ⌜(pMF g0 decOp).step S (x, o) = some S'⌝) -∗ |={∅, ⊤ \ pendDE}=> K o)

theorem pendDE_subN : ⊤ \ pendDE ⊆ ⊤ \ (↑pendDN : CoPset) := by
  intro p hp
  have h := pendDE_sub p hp
  simp only [Std.LawfulSet.mem_diff] at h ⊢
  exact ⟨CoPset.mem_full, h.2⟩

variable {O : Type}

/-- **The store's slot update** (`storeSvc.upd`, DESIGN-K10-0 §2), over the invariant's names: the
invariant, and one of
- no commit (a read's other attempt, or a read whose client committed with no answer): persistent, `Φ` of
  any output from its facts (`factsOf i o`);
- landing (a write whose client committed with no answer): its token `pendTokD γp n i`, and `Φ` from the facts;
- commit (the answered attempt): lintest's update for `i`, and `Φ o` of the output `o` the far side returns
  from its post at the committed answer `o_c` (`srvOk i o_c o`: Serve's post at `o_c` and the wire's
  description of its answer) and what committing lintest with `o_c` gave.
The input's facts `inOk i` (persistent: the client's precondition, `kInOk` at the store's configuration)
travel with the update to the far side, where `Serve` needs them.
The names are explicit here; the service fixes them through a once-value when its wire is assembled. -/
def storeUpdD (γ : KNames) (γl γp : GName) (g0 : HSt) (factsOf : Input → O → IProp GF)
    (inOk : Input → IProp GF) (srvOk : Input → GoInterface → O → IProp GF) (i : Input) (Φ : O → IProp GF) :
    IProp GF :=
  iprop(pendCtxD γ γl γp g0 ∗ □ inOk i ∗
    ((⌜isWriteL i = false⌝ ∗ □ (∀ o, factsOf i o -∗ Φ o)) ∨
     (∃ n, pendTokD γp n i ∗ (∀ o, factsOf i o -∗ Φ o)) ∨
     (∃ K : GoInterface → IProp GF, ▷ linAUD γl g0 (boxIn i) K ∗
       (∀ o_c o, srvOk i o_c o -∗ K o_c -∗ Φ o))))

/-- A read's update with no result is persistent (`Do`'s `□ S.upd i Fu`). -/
theorem storeUpdD_read (γ : KNames) (γl γp : GName) (g0 : HSt) (factsOf : Input → O → IProp GF)
    (inOk : Input → IProp GF) (srvOk : Input → GoInterface → O → IProp GF) (i : Input)
    (hr : isWriteL i = false) :
    pendCtxD (GF := GF) γ γl γp g0 ∗ □ inOk i ⊢ □ storeUpdD γ γl γp g0 factsOf inOk srvOk i (factsOf i) := by
  iintro ⟨#Hinv, #Hin⟩
  imodintro
  iunfold storeUpdD
  isplitr
  · iexact Hinv
  isplitr
  · imodintro; iexact Hin
  ileft
  isplitr
  · ipureintro; exact hr
  imodintro
  iintro %o H
  iexact H

/-- **The client's choice** (`pendD_choice`, the analog of `remote`'s `pend_choice`), in `Do.spec_svc`'s
choice form over `storeUpdD`: from lintest's update for `i` and a later credit, if an answer will come, the
commit branch (lintest commits at the answered firing; `Φb o` is the far side's post with what the commit
gave); if none will, lintest commits now with the unknown answer `ou` (a write's: an error, minting its
pending token, the landing branch; a read's: a step that keeps every configuration, the no-commit branch). -/
theorem pendD_choice (γ : KNames) (γl γp : GName) (g0 : HSt) (factsOf : Input → O → IProp GF)
    (inOk : Input → IProp GF) (srvOk : Input → GoInterface → O → IProp GF) (Pk : List w8 → O → Prop) (i : Input)
    (ou : GoInterface) (K : GoInterface → IProp GF)
    (hW : isWriteL i = true → decOp (boxIn i, ou) = some (i, .err))
    (hR : isWriteL i = false → ∃ a, decOp (boxIn i, ou) = some (i, a) ∧
      ∀ c, linkv.PStep (kSpec g0) c i a c) :
    ⊢ pendCtxD (GF := GF) γ γl γp g0 -∗ □ inOk i -∗ £ 1 -∗ ▷ linAUD γl g0 (boxIn i) K -∗
      ∀ (known : Bool) (bs : List w8), |={⊤}=> if known then
        (∃ Φb : O → IProp GF, storeUpdD γ γl γp g0 factsOf inOk srvOk i Φb ∗
          (∀ o, ⌜Pk bs o⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗ ∃ o_c, srvOk i o_c o ∗ K o_c))
        else (K ou ∗ storeUpdD γ γl γp g0 factsOf inOk srvOk i (factsOf i)) := by
  iintro #Hinv #Hin Hlc HU %known %bs
  cases known with
  | true =>
    simp only [↓reduceIte]
    imodintro
    iexists (fun o => iprop(∃ o_c, srvOk i o_c o ∗ K o_c))
    isplitl [HU]
    · iunfold storeUpdD
      isplitr
      · iexact Hinv
      isplitr
      · imodintro; iexact Hin
      iright; iright
      iexists K
      iframe HU
      iintro %o_c %o Hs HK
      iexists o_c
      iframe
    · iintro %o %_ H _
      imodintro
      iexact H
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤) (P := linAUD γl g0 (boxIn i) K)) $$ Hlc HU with HU
    iunfold pendCtxD at Hinv
    iinv Hinv with >Hi Hclose
    iunfold pendDBody at Hi
    icases Hi with ⟨%Sf, %Sl, %M, %nx, Hf, Hl, HM, %Hok⟩
    imod (fupd_mask_subseteq pendDE_subN) with Hclose1
    iunfold linAUD at HU
    imod HU with ⟨%S0, H0, HK⟩
    cases hw : isWriteL i with
    | true =>
      imod (pendD_commitW γ γl γp g0 Hok hw (hW hw)) $$ [Hf Hl HM H0] with ⟨%S', %Hs, H0, Htok, Hb⟩
      · iframe
      imod HK $$ [H0] with HK
      · iframe H0; ipureintro; exact Hs
      imod Hclose1 with -
      imod Hclose $$ [Hb] with -
      · inext; iexact Hb
      imodintro
      iframe HK
      iunfold storeUpdD
      isplitr
      · iunfold pendCtxD; iexact Hinv
      isplitr
      · imodintro; iexact Hin
      iright; ileft
      iexists nx
      iframe Htok
      iintro %o H
      iexact H
    | false =>
      obtain ⟨a, hd, hx⟩ := hR hw
      imod (pendD_commitR γ γl γp g0 Hok hx hd) $$ [Hf Hl HM H0] with ⟨%S', %Hs, H0, Hb⟩
      · iframe
      imod HK $$ [H0] with HK
      · iframe H0; ipureintro; exact Hs
      imod Hclose1 with -
      imod Hclose $$ [Hb] with -
      · inext; iexact Hb
      imodintro
      iframe HK
      iunfold storeUpdD
      isplitr
      · iunfold pendCtxD; iexact Hinv
      isplitr
      · imodintro; iexact Hin
      ileft
      isplitr
      · ipureintro; exact hw
      imodintro
      iintro %o H
      iexact H

end defs

end k8s_dist
end EtcdGrove
end Perennial
