/-
Lean-first (no Rocq counterpart).

# #68 H2b: the traced deployment's start, the protocols' part (helper mg, 2026-11-30)

What the start of `hraft_antithesis_robust_nocrash`'s deployment allocates of raft's protocol ghost state
(`gprot`) and of the report protocol (`Proto/Defs.lean`'s `antInv`), and what each machine gets of them
(`notes/hraft-antithesis-h2-refinement.md` §9, "Helper mg").

**Two stages, because raft's protocol needs time receipts.** `gprot.alloc_init` (raft's invariant `Inv`)
takes two time receipts (`⧗ 2`: the invariant holds `receipt (maxT + maxI)`, `1 + 1` at the bootstrapped
state), which only a program's counted steps issue (`wp_GoInstruction_receipt`); the deployment's start
(the fancy update before any machine runs) has none. So:

* **at the start** (`antPre_start`, no receipts): raft's protocol names, with the run's configuration fixed
  (`gprot.alloc_names … (fx := true)`: `cfgFixed = true`; the servers `sidsUpTo n`, the genesis
  `genesisOf (bootSrvs n)`: every server a bootstrap voter), its state before the invariant (`allocPre`)
  and `opsAuth γg ∅`; and every ghost name of the report protocol with its full ownership (`antPre`: the
  collector's table at `(replicate n (0, 0), init0 (checkCfg D))`, the empty token and ticket maps, each
  server's view at `bootV g`, slot at `(0, false)`, taken counter at `0`, empty registrations and empty arm
  slot);
* **at the draw** (`ant_draw`, with `⧗ 2`, by whichever program first has them): raft's invariant
  (`alloc_init`) and the bootstrapped state's lower bound (`gprot.allocPre_psLb`), the client quarter of
  every server's image into the σ link (`lkC`), and **`antInv` from `sim_init`** (every node at
  `bootV g`, the checker at `init0 cfg`, raft at `proto.init`); out come the collector's ghost
  (`(antProto ac).G (replicate n (0, 0)) { state := init0 cfg }`, `collector.New`'s premise) and every
  server's package (`antSrvPkg`: raft's `alloc_init` bundle with raft's quarter of its image, and its
  tracer's halves).

`ant_draw_deploy` is `ant_draw` at a well-formed deployment's parameters. What the start does not do yet,
and why, is `notes/hraft-antithesis-h2-refinement.md` §9 ("Helper mg": who draws, the collector's share,
the world's services, the admin's context).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Link
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Logs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI Iris.ProofMode HraftCheck HraftSim HraftCollect
open github_com.hashicorp.raft github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

/-! ## Pure: the start's state -/

section pure

theorem cpN_empty (j : SID) (m : Fact) : cpN (∅ : GMap CpT Unit) j m = 0 := by
  unfold cpN
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  have h := (GMap.mem_dom_list (∅ : GMap CpT Unit) x).1 hx
  simp at h

/-- The copy count holds at the checker's start with no ticket. -/
theorem copyOk_init0 (cfg : HraftCheck.Config) : CopyOk (init0 cfg) ∅ := by
  refine ⟨by simp [init0], by simp [init0], fun j m => Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · rw [cpN_empty]
    show (0 : Int) ≤ count ((List.replicate cfg.server.length ([] : List DoneItem))[posN (init0 cfg) (nameOf j)]!) m
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> exact Int.le_of_eq rfl
  · rw [cpN_empty]; intro h; exact absurd h (Nat.lt_irrefl 0)

/-- A bootstrap voter's first image is its image at the bootstrapped state. -/
theorem imgOk_init (srvs : List SID) (g : proto.Entry) (cv : List w8 → List SID) (j : SID) :
    ImgOk (init srvs g cv) j (img0 cv g j) := by
  refine ⟨rfl, ?_, ?_, ?_, Nat.le_refl _⟩
  · show 0 = (initSrv cv g j).vterm
    unfold initSrv; split <;> rfl
  · simp [vsetOf, init, img0]
  · simp [ledOf, init, img0]

/-- A bootstrap voter's first image is what its stores hold before its boot (`bootV`). -/
theorem imgD_boot (cv : List w8 → List SID) (g : proto.Entry) (j : SID) (hj : j ∈ cv g.data) :
    ImgD (img0 cv g j) (bootV g).dur := by
  unfold ImgD img0 initSrv bootV
  rw [if_pos hj]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The invariant's first state: the collector's table with no report, the checker at `init0 cfg`, raft
at `init srvs g cv`, every view `bootV g`, no token, no ticket. -/
abbrev antSt0 (cfg : HraftCheck.Config) (srvs : List SID) (g : proto.Entry) (cv : List w8 → List SID) : AntSt :=
  ⟨List.replicate srvs.length (W64 0, W64 0), init0 cfg, init srvs g cv, fun _ => bootV g, ∅, ∅⟩

end pure

/-! ## The report protocol's names, before raft's protocol -/

section names
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- One server's names of the report protocol (view, slot, taken counter, registrations, arm slot, (helper fa)
FSM position), fully owned at their first values. -/
def antSrvG (n : GName × GName × GName × GName × GName × GName) (v0 : NodeV) : IProp GF :=
  iprop(ghostVar n.1 1 v0 ∗ ghostVar n.2.1 1 ((0 : Nat), false) ∗ monoNatAuthOwn n.2.2.1 1 0 ∗
    ghostMapAuth (K := Nat) (V := RegV) n.2.2.2.1 1 ∅ ∗ ghostVar n.2.2.2.2.1 1 (none : ArmV) ∗
    ghostVar n.2.2.2.2.2 1 (0 : Nat))

theorem antSrvs_alloc (v0 : NodeV) (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ N : SID → GName × GName × GName × GName × GName × GName,
      [∗list] i ∈ vs, antSrvG (GF := GF) (N i) v0 := by
  induction vs with
  | nil =>
    iexists (fun _ => (0, 0, 0, 0, 0, 0))
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) v0 with ⟨%a, Ha⟩
    imod ghostVar_alloc (GF := GF) ((0 : Nat), false) with ⟨%b, Hb⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%c, Hc, -⟩
    imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := RegV) with ⟨%d, Hd⟩
    imod ghostVar_alloc (GF := GF) (none : ArmV) with ⟨%e, He⟩
    imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%f, Hf⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then (a, b, c, d, e, f) else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha Hb Hc Hd He Hf]
    · simp only [if_true]; unfold antSrvG; iframe
    · iapply bigSepL_congr_mem rest (fun i => antSrvG (GF := GF) (N i) v0) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- (helper fc) Each server's deposit slot's map, allocated empty. -/
theorem antDeps_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ N : SID → GName, [∗list] i ∈ vs, ghostMapAuth (GF := GF) (K := Nat) (V := GName) (N i) 1 ∅ := by
  induction vs with
  | nil =>
    iexists (fun _ => 0)
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName) with ⟨%a, Ha⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then a else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · simp only [if_true]; iexact Ha
    · iapply bigSepL_congr_mem rest (fun i => ghostMapAuth (GF := GF) (K := Nat) (V := GName) (N i) 1 ∅) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- (helper fd) Each server's tie, allocated unset. -/
theorem antTies_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ N : SID → GName, [∗list] i ∈ vs, dghostVar (GF := GF) (N i) (DFrac.own 1) (none : Option GName) := by
  induction vs with
  | nil =>
    iexists (fun _ => 0)
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%a, Ha⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then a else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · simp only [if_true]; iexact Ha
    · iapply bigSepL_congr_mem rest (fun i => dghostVar (GF := GF) (N i) (DFrac.own 1) (none : Option GName)) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- (helper ha) One server's flight names (the cell, the idle token, the flight map, the answers' records; helper he: the
flight token, the reports, the view's flight pin, the commit tie), fully owned at their first values (no request in
flight, the token idle, nothing answered). -/
abbrev FltN := GName × GName × GName × GName × GName × GName × GName × GName

def antFltG (n : FltN) : IProp GF :=
  iprop(ghostVar n.1 1 (none : Option SpscNames) ∗ ghostVar n.2.1 1 true ∗
    ghostMapAuth (K := SpscNames) (V := NetMsg × FSt) n.2.2.1 1 ∅ ∗
    ghostMapAuth (K := SpscNames) (V := NetMsg × Bool × Nat × Img) n.2.2.2.1 1 ∅ ∗
    ghostVar n.2.2.2.2.1 1 (none : Option NetMsg) ∗ ghostMapAuth (K := SpscNames) (V := RepV) n.2.2.2.2.2.1 1 ∅ ∗
    ghostVar n.2.2.2.2.2.2.1 1 (none : Option Fact) ∗ dghostVar n.2.2.2.2.2.2.2 (DFrac.own 1) (none : Option GName))

theorem antFlts_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ N : SID → FltN, [∗list] i ∈ vs, antFltG (GF := GF) (N i) := by
  induction vs with
  | nil =>
    iexists (fun _ => (0, 0, 0, 0, 0, 0, 0, 0))
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) (none : Option SpscNames) with ⟨%a, Ha⟩
    imod ghostVar_alloc (GF := GF) true with ⟨%b, Hb⟩
    imod ghost_map_alloc_empty (GF := GF) (K := SpscNames) (V := NetMsg × FSt) with ⟨%c, Hc⟩
    imod ghost_map_alloc_empty (GF := GF) (K := SpscNames) (V := NetMsg × Bool × Nat × Img) with ⟨%d, Hd⟩
    imod ghostVar_alloc (GF := GF) (none : Option NetMsg) with ⟨%e, He⟩
    imod ghost_map_alloc_empty (GF := GF) (K := SpscNames) (V := RepV) with ⟨%f, Hf⟩
    imod ghostVar_alloc (GF := GF) (none : Option Fact) with ⟨%g, Hg⟩
    imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%h, Hh⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then (a, b, c, d, e, f, g, h) else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha Hb Hc Hd He Hf Hg Hh]
    · simp only [if_true]; unfold antFltG; iframe
    · iapply bigSepL_congr_mem rest (fun i => antFltG (GF := GF) (N i)) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- (#68 H2b, helper hu: §12.6.2) One server's epoch names (the live epoch, the closed counter, the records, the seen
counter), fully owned at their first values. -/
abbrev EpN := GName × GName × GName × GName × GName × GName × GName × GName × GName × GName × GName

/-- (helper hx: §12.8.d) with the TimeoutNow token, whole at `false`; (helper hz: §12.8.f) the answered TimeoutNow
(`none`) and the two flushes (idle, `0`); (helper ia) the answered unsent TimeoutNow (`none`). -/
def antEpG (n : EpN) : IProp GF :=
  iprop(ghostVar n.1 1 (none : Option (Nat × Nat × Nat × Nat)) ∗ monoNatAuthOwn n.2.1 1 0 ∗
    ghostMapAuth (K := Nat) (V := Nat × Nat × Nat) n.2.2.1 1 ∅ ∗ monoNatAuthOwn n.2.2.2.1 1 0 ∗
    ghostVar n.2.2.2.2.1 1 false ∗ ghostVar n.2.2.2.2.2.1 1 (none : Option (Bool × SpscNames)) ∗
    ghostVar n.2.2.2.2.2.2.1 1 (0 : Nat) ∗ ghostVar n.2.2.2.2.2.2.2.1 1 (0 : Nat) ∗
    ghostVar n.2.2.2.2.2.2.2.2.1 1 (none : Option SpscNames) ∗ ghostVar n.2.2.2.2.2.2.2.2.2.1 1 (false, false) ∗
    ghostVar n.2.2.2.2.2.2.2.2.2.2 1 (none : Option SpscNames))

theorem antEps_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ N : SID → EpN, [∗list] i ∈ vs, antEpG (GF := GF) (N i) := by
  induction vs with
  | nil =>
    iexists (fun _ => (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) (none : Option (Nat × Nat × Nat × Nat)) with ⟨%a, Ha⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%b, Hb, -⟩
    imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat × Nat × Nat) with ⟨%c, Hc⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%d, Hd, -⟩
    imod ghostVar_alloc (GF := GF) false with ⟨%x, Hx⟩
    imod ghostVar_alloc (GF := GF) (none : Option (Bool × SpscNames)) with ⟨%t1, Ht1⟩
    imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%t2, Ht2⟩
    imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%t3, Ht3⟩
    imod ghostVar_alloc (GF := GF) (none : Option SpscNames) with ⟨%t4, Ht4⟩
    imod ghostVar_alloc (GF := GF) (false, false) with ⟨%t5, Ht5⟩
    imod ghostVar_alloc (GF := GF) (none : Option SpscNames) with ⟨%t6, Ht6⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then (a, b, c, d, x, t1, t2, t3, t4, t5, t6) else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha Hb Hc Hd Hx Ht1 Ht2 Ht3 Ht4 Ht5 Ht6]
    · simp only [if_true]; unfold antEpG; iframe
    · iapply bigSepL_congr_mem rest (fun i => antEpG (GF := GF) (N i)) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- (helper hu) A server's epoch names: the node part's quarter, and the rest (`epX`). -/
theorem antEpG_split (γ : AntNames) (i : SID) :
    antEpG (GF := GF) (γ.pv i, γ.pcl i, γ.prd i, γ.psn i, γ.xf i, γ.ta i, γ.fls i, γ.flo i, γ.xo i, γ.xm i, γ.rd i) ⊢
      ghostVar (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ∗ (epX γ i ∗ taH γ i none) := by
  unfold antEpG epX epXR taH
  iintro ⟨Hv, Hc, Hr, Hs, Hx, Ht, Hf1, Hf2, Hf3, Hxm, Hrd⟩
  ihave ⟨Ht1, Ht2⟩ := (ghostVar_split_half (γ.ta i) 1 (none : Option (Bool × SpscNames))).1 $$ Ht
  ihave ⟨Hxm1, Hxm2⟩ := (ghostVar_split_half (γ.xm i) 1 (false, false)).1 $$ Hxm
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half (γ.pv i) 1 (none : Option (Nat × Nat × Nat × Nat))).1 $$ Hv
  ihave ⟨Hv2, Hv3⟩ := (ghostVar_split_half (γ.pv i) (1 : Qp).half (none : Option (Nat × Nat × Nat × Nat))).1 $$ Hv2
  isplitl [Hv3]; · iexact Hv3
  isplitr [Ht2]; rotate_left; · iexact Ht2
  isplitr [Hxm2]; rotate_left; · iexact Hxm2
  isplitl [Hv1]; · iexact Hv1
  isplitl [Hv2]; · iexact Hv2
  iframe

/-- (helper ha) A server's flight names: the σ link's part (the maps, its halves of the cell and of the idle token;
helper he: the flight token, the reports) and the tracer's halves (helper he: with the pin and the commit tie). -/
theorem antFltG_split (γ : AntNames) (i : SID) :
    antFltG (GF := GF) (γ.cell i, γ.fr i, γ.fl i, γ.fd i, γ.ft i, γ.rp i, γ.vf i, γ.tci i) ⊢
      (ghostMapAuth (K := SpscNames) (V := NetMsg × FSt) (γ.fl i) 1 ∅ ∗
        ghostMapAuth (K := SpscNames) (V := NetMsg × Bool × Nat × Img) (γ.fd i) 1 ∅ ∗ cellH γ i none ∗ frH γ i ∗
        slX0 γ i) ∗
      (cellH γ i none ∗ frH γ i ∗ trX γ i) := by
  unfold antFltG cellH frH slX0 trX
  iintro ⟨Hc, Hf, Hl, Hd, Ht, Hr, Hv, Hci⟩
  ihave ⟨Hc1, Hc2⟩ := (ghostVar_split_half (γ.cell i) 1 (none : Option SpscNames)).1 $$ Hc
  ihave ⟨Hf1, Hf2⟩ := (ghostVar_split_half (γ.fr i) 1 true).1 $$ Hf
  iframe

/-- (helper ha) **A server's slot at the draw**: its arm slot empty, no deposit, no flight. -/
theorem srvSlot_init (γ : AntNames) (γa : SID → GName) (i : SID) (m : Img) :
    armH (GF := GF) γa i none ∗ ghostMapAuth (K := Nat) (V := GName) (γ.dep i) 1 ∅ ∗
      (ghostMapAuth (K := SpscNames) (V := NetMsg × FSt) (γ.fl i) 1 ∅ ∗
        ghostMapAuth (K := SpscNames) (V := NetMsg × Bool × Nat × Img) (γ.fd i) 1 ∅ ∗ cellH γ i none ∗ frH γ i ∗
        slX0 γ i) ∗ taH γ i none ⊢
      srvSlot γ γa i m := by
  iintro ⟨Ha, Hd, ⟨Hl, Hfd, Hc, Hf, Hx⟩, Hta⟩
  unfold srvSlot
  iexists none, ∅, 0, ∅, ∅, ∅, none
  iframe Ha Hd Hl Hfd Hc Hf
  isplitr; · simp only [armDep]; itrivial
  isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
  isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
  isplitl [Hx Hta]
  · unfold slX0 slotX
    icases Hx with ⟨Ht, Hr⟩
    iexists none, ∅
    ihave ⟨Ht1, Ht2⟩ := (ghostVar_split_half (γ.ft i) 1 (none : Option NetMsg)).1 $$ Ht
    unfold ftB ftH
    iframe Ht1 Ht2 Hr
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · rw [openMsg_none]; unfold vfO; itrivial
    isplitl [Hta]; · rw [taOf_none]; iexact Hta
    ipureintro
    refine ⟨(fun _ h => by cases h), ?_⟩
    unfold RpOk
    exact ⟨fun k x h => by simp at h, fun k e h => by simp at h⟩
  ipureintro
  exact { kc := fun j g h => by simp at h
          arm := fun w r v h => by cases h
          fl := fun k => by simp
          fdm := fun k x h => by simp at h
          fdn := fun k e h => by simp at h
          opn := fun k e h => by simp at h
          cell := fun k h => by cases h
          out := fun k e h => by simp at h
          frz := fun k x h => by cases h }

/-- **The report protocol's ghost state before raft's protocol exists** (names `γ`, arm slots `γa`, over
the servers `ids`): the collector's table at `(nodes0, S0)`, the empty token and ticket maps, and each
server's view at `v0`, slot at `(0, false)`, taken counter at `0`, no registration, arm slot empty. -/
def antPre (γ : AntNames) (γa : SID → GName) (ids : List SID) (nodes0 : List (w64 × w64)) (S0 : State)
    (v0 : NodeV) : IProp GF :=
  iprop(ghostVar γ.coll 1 (nodes0, S0) ∗ ghostMapAuth γ.tok 1 (∅ : GMap Tok Unit) ∗
    ghostMapAuth γ.cp 1 (∅ : GMap CpT Unit) ∗
    ([∗list] i ∈ ids, antSrvG (γ.view i, γ.slot i, γ.tk i, γ.reg i, γa i, γ.app i) v0) ∗
    ([∗list] i ∈ ids, ghostMapAuth (K := Nat) (V := GName) (γ.dep i) 1 ∅) ∗
    ([∗list] i ∈ ids, dghostVar (γ.tie i) (DFrac.own 1) (none : Option GName)) ∗
    ([∗list] i ∈ ids, antFltG (γ.cell i, γ.fr i, γ.fl i, γ.fd i, γ.ft i, γ.rp i, γ.vf i, γ.tci i)) ∗
    [∗list] i ∈ ids, antEpG (γ.pv i, γ.pcl i, γ.prd i, γ.psn i, γ.xf i, γ.ta i, γ.fls i, γ.flo i, γ.xo i, γ.xm i, γ.rd i))

/-- **The report protocol's names, allocated** (no receipt needed). -/
theorem antPre_alloc (ids : List SID) (hnd : ids.Nodup) (nodes0 : List (w64 × w64)) (S0 : State)
    (v0 : NodeV) : ⊢ |==> ∃ (γ : AntNames) (γa : SID → GName), antPre (GF := GF) γ γa ids nodes0 S0 v0 := by
  imod ghostVar_alloc (GF := GF) (nodes0, S0) with ⟨%gc, Hc⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Tok) (V := Unit) with ⟨%gt, Ht⟩
  imod ghost_map_alloc_empty (GF := GF) (K := CpT) (V := Unit) with ⟨%gp, Hp⟩
  imod antSrvs_alloc (GF := GF) v0 ids hnd with ⟨%N, HN⟩
  imod antDeps_alloc (GF := GF) ids hnd with ⟨%Nd, HNd⟩
  imod antTies_alloc (GF := GF) ids hnd with ⟨%Nt, HNt⟩
  imod antFlts_alloc (GF := GF) ids hnd with ⟨%Nf, HNf⟩
  imod antEps_alloc (GF := GF) ids hnd with ⟨%Ne, HNe⟩
  imodintro
  iexists ⟨gc, fun i => (N i).1, fun i => (N i).2.1, fun i => (N i).2.2.1, fun i => (N i).2.2.2.1, gt, gp,
    fun i => (N i).2.2.2.2.2, Nd, Nt, fun i => (Nf i).1, fun i => (Nf i).2.1, fun i => (Nf i).2.2.1,
    fun i => (Nf i).2.2.2.1, fun i => (Nf i).2.2.2.2.1, fun i => (Nf i).2.2.2.2.2.2.1, fun i => (Nf i).2.2.2.2.2.1,
    fun i => (Nf i).2.2.2.2.2.2.2, fun i => (Ne i).1, fun i => (Ne i).2.1, fun i => (Ne i).2.2.1,
    fun i => (Ne i).2.2.2.1, fun i => (Ne i).2.2.2.2.1, fun i => (Ne i).2.2.2.2.2.1, fun i => (Ne i).2.2.2.2.2.2.1,
    fun i => (Ne i).2.2.2.2.2.2.2.1, fun i => (Ne i).2.2.2.2.2.2.2.2.1, fun i => (Ne i).2.2.2.2.2.2.2.2.2.1,
    fun i => (Ne i).2.2.2.2.2.2.2.2.2.2⟩
  iexists fun i => (N i).2.2.2.2.1
  unfold antPre
  iframe Hc Ht Hp HN HNd HNt
  isplitl [HNf]; · iexact HNf
  iexact HNe

end names

/-! ## The draw: raft's invariant and the report protocol's -/

section draw
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- The report protocol's context of the draw: names `γ`, checker configuration `cfg`, raft's protocol
`γg` (its servers the nodes), the σ link `lkC` over the arm slots `γa`, the store wrappers' evidence
`fired` and the link's mask (the server program's choices), the run's configuration fixed. -/
abbrev antCtxOf (γ : AntNames) (cfg : HraftCheck.Config) (γg : GNames) (γa : SID → GName)
    (fired : SID → Write → IProp GF) (linkMask : CoPset) (hfx : γg.cfgFixed = true) : AntCtx GF where
  γ := γ
  cfg := cfg
  ids := γg.srvs
  γg := γg
  lk := lkC γ γg γg.srvs γa
  lk_timeless := fun σ D => lkC_timeless γ γg γg.srvs γa σ D
  fired := fired
  linkMask := linkMask
  fixed := hfx

/-- **Server `i`'s package of the draw**: raft's (`gprot.alloc_init`'s bundle, with raft's quarter of its
image: what `NewRaft`'s server share holds) and its tracer's halves of the report protocol (its view at
`bootV g`, its slot idle at `0`, its arm slot empty). -/
def antSrvPkg (ac : AntCtx GF) (γa : SID → GName) (i : SID) : IProp GF :=
  iprop(isSrv ac.γg i ∗ srvOwn ac.γg i (initSrv ac.γg.cv ac.γg.g i) ∗ durView ac.γg i (1 : Qp).half 0 ∗
    termCouple ac.γg i (initSrv ac.γg.cv ac.γg.g i).term ∗ logCouple ac.γg i (initSrv ac.γg.cv ac.γg.g i).log ∗
    cidxCouple ac.γg i 0 ∗ imgQ ac.γg i (img0 ac.γg.cv ac.γg.g i) ∗
    viewH ac.γ i (bootV ac.γg.g) ∗ slotH ac.γ i 0 false ∗ armH γa i none ∗
    monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0 ∗ ghostVar (ac.γ.app i) 1 (0 : Nat) ∗
    dghostVar (ac.γ.tie i) (DFrac.own 1) (none : Option GName) ∗ cellH ac.γ i none ∗ frH ac.γ i ∗ trX ac.γ i ∗
    epX ac.γ i)

/-- One server's names at the draw: its node part of the invariant, its arm slot (the link's half), and its
tracer's halves. -/
theorem antSrvG_split (ac : AntCtx GF) (γa : SID → GName) (X : AntSt) (k : Nat) (i : SID)
    (hk : X.nodes[k]? = some (W64 0, W64 0)) (hv : X.V i = bootV ac.γg.g) :
    antSrvG (GF := GF) (ac.γ.view i, ac.γ.slot i, ac.γ.tk i, ac.γ.reg i, γa i, ac.γ.app i) (X.V i) ∗
      ghostVar (ac.γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ⊢
      nodeAt ac X k i ∗ armH γa i none ∗
        (viewH ac.γ i (X.V i) ∗ slotH ac.γ i 0 false ∗ armH γa i none ∗
          monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0 ∗ ghostVar (ac.γ.app i) 1 (0 : Nat)) := by
  unfold antSrvG
  iintro ⟨⟨Hv, Hs, Htk, Hreg, Ha, Hap⟩, Hpv⟩
  ihave ⟨Htk, Htk2⟩ := (monoNat_split_half (GF := GF) (ac.γ.tk i) 0).1 $$ Htk
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half (ac.γ.view i) 1 (X.V i)).1 $$ Hv
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half (ac.γ.slot i) 1 ((0 : Nat), false)).1 $$ Hs
  ihave ⟨Ha1, Ha2⟩ := (ghostVar_split_half (γa i) 1 (none : ArmV)).1 $$ Ha
  isplitl [Hv1 Hs1 Htk Hreg Hpv]
  · unfold nodeAt nodeInv
    iexists (W64 0, W64 0)
    isplitr; · ipureintro; exact hk
    iexists 0, 0, false, ∅
    unfold slotH viewH
    iframe Hs1 Hreg Hv1
    isplitl [Htk]
    · unfold tkA; ileft; iframe Htk; ipureintro; rfl
    isplitl [Hpv]
    · unfold epN; iexists none; iframe Hpv; ipureintro; exact epOk_none _
    isplitr
    · ipureintro
      refine ⟨fun s y h => by simp at h, by simp, fun _ => rfl, fun h => absurd rfl h, fun _ => hv⟩
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Ha1]
  · unfold armH; iexact Ha1
  unfold viewH slotH armH
  iframe Hv2 Hs2 Ha2 Htk2 Hap

/-- **The draw** (with two time receipts): from raft's protocol before its invariant (`allocPre γg`, the
run's configuration fixed, every server a bootstrap voter) and the report protocol's names at their start
(`antPre`), raft's invariant `Inv γg`, **the report protocol's invariant `antInv` from `sim_init`** (every
node at `bootV g`, the checker at `init0 cfg`, raft at `proto.init`, the σ link at the bootstrapped state's
lower bound with the client quarter of every image), the collector's ghost at its start (`collector.New`'s
premise), and every server's package (`antSrvPkg`). -/
theorem ant_draw (E : CoPset) (cfg : HraftCheck.Config) (γg : GNames) (γ : AntNames) (γa : SID → GName)
    (fired : SID → Write → IProp GF) (linkMask : CoPset)
    (hnd : γg.srvs.Nodup) (hne : ∀ j ∈ γg.srvs, j ≠ []) (hg1 : γg.g.term = 1) (hgk : γg.g.kind = kConfig)
    (hcv : cfgValid γg.srvs (γg.cv γg.g.data)) (hfx : γg.cfgFixed = true)
    (hall : ∀ j ∈ γg.srvs, j ∈ γg.cv γg.g.data)
    (hcfg : cfg.server = setOf (γg.srvs.map nameOf)) (hnil : cfg.nil = []) :
    allocPre (GF := GF) γg ∗ receipt 2 ∗
      antPre γ γa γg.srvs (List.replicate γg.srvs.length (W64 0, W64 0)) (init0 cfg) (bootV γg.g) ⊢
    |={E}=> Inv γg ∗ antInv (antCtxOf γ cfg γg γa fired linkMask hfx) ∗
      (antProto (antCtxOf γ cfg γg γa fired linkMask hfx)).G
        (List.replicate γg.srvs.length (W64 0, W64 0)) { state := init0 cfg } ∗
      [∗list] i ∈ γg.srvs, antSrvPkg (antCtxOf γ cfg γg γa fired linkMask hfx) γa i := by
  iintro ⟨Hpre, Hr, Hant⟩
  ihave ⟨Hpre, #Hlb⟩ := allocPre_psLb γg $$ Hpre
  imod alloc_init γg E hnd hne hg1 hgk hcv (fun _ => hall) $$ [Hpre Hr] with ⟨#HI, Hsrvs, Himgs⟩
  · iframe Hpre Hr
  unfold antPre
  icases Hant with ⟨Hcoll, Htok, Hcp, Hns, Hdeps, Hties, Hflts, Heps⟩
  ihave ⟨Hc1, Hc2⟩ := (ghostVar_split_half γ.coll 1 _).1 $$ Hcoll
  -- (helper hu) each server's epoch names: the node part's quarter, and the rest for its package
  ihave Heps := BigSepL.bigSepL_mono (l := γg.srvs)
    (Φ := fun _ i => antEpG (GF := GF) (γ.pv i, γ.pcl i, γ.prd i, γ.psn i, γ.xf i, γ.ta i, γ.fls i, γ.flo i, γ.xo i, γ.xm i, γ.rd i))
    (Ψ := fun _ i => iprop(ghostVar (GF := GF) (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ∗
      (epX γ i ∗ taH γ i none)))
    (fun {_ i} _ => antEpG_split γ i) $$ Heps
  ihave ⟨Hep4, HepX⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Heps
  ihave ⟨HepX, Htas⟩ := BigSepL.bigSepL_sep_eqv.1 $$ HepX
  ihave Hns := BigSepL.bigSepL_sep_eqv.2 $$ [Hns Hep4]
  · isplitl [Hns]; · iexact Hns
    iexact Hep4
  -- each server's names: its node part, its arm slot, its tracer's halves
  ihave Hns := BigSepL.bigSepL_mono (l := γg.srvs)
    (Φ := fun _ i => iprop(antSrvG (GF := GF) (γ.view i, γ.slot i, γ.tk i, γ.reg i, γa i, γ.app i) (bootV γg.g) ∗
      ghostVar (GF := GF) (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat))))
    (Ψ := fun k i => iprop(nodeAt (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx) (antSt0 cfg γg.srvs γg.g γg.cv) k i ∗ armH γa i none ∗
      (viewH γ i (bootV γg.g) ∗ slotH γ i 0 false ∗ armH γa i none ∗
        monoNatAuthOwn (γ.tk i) (1 : Qp).half 0 ∗ ghostVar (γ.app i) 1 (0 : Nat))))
    (fun {k i} hk => by exact antSrvG_split (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx) γa (antSt0 cfg γg.srvs γg.g γg.cv) k i (by
      have hkl : k < γg.srvs.length := (List.getElem?_eq_some_iff.1 hk).1
      show (List.replicate γg.srvs.length (W64 0, W64 0))[k]? = _
      rw [List.getElem?_replicate, if_pos hkl]) rfl) $$ Hns
  ihave ⟨Hnodes, Hns⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hns
  ihave ⟨Harm, Htr⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hns
  ihave ⟨Hq1, Hq2⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Himgs
  have hpure : antPure (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx) (antSt0 cfg γg.srvs γg.g γg.cv) :=
    ⟨sim_init cfg γg.srvs γg.g γg.cv hg1 hgk hall hcfg hnil, init_inv γg.srvs γg.g γg.cv hnd hg1 hgk hcv,
      rfl, hnd, List.length_replicate, fun t u h => by simp at h, copyOk_init0 cfg,
      ⟨fixed_init γg.srvs γg.g γg.cv hall, lsa_init γg.srvs γg.g γg.cv⟩,
      fun _ _ _ _ _ h => by simp [init0] at h⟩
  ihave #Hall : tokAll (GF := GF) γ (∅ : GMap Tok Unit) $$ []
  · unfold tokAll
    iintro !> %t %h
    simp at h
  ihave Hflts := BigSepL.bigSepL_mono (l := γg.srvs)
    (Φ := fun _ i => antFltG (GF := GF) (γ.cell i, γ.fr i, γ.fl i, γ.fd i, γ.ft i, γ.rp i, γ.vf i, γ.tci i))
    (Ψ := fun _ i => iprop((ghostMapAuth (K := SpscNames) (V := NetMsg × FSt) (γ.fl i) 1 ∅ ∗
        ghostMapAuth (K := SpscNames) (V := NetMsg × Bool × Nat × Img) (γ.fd i) 1 ∅ ∗ cellH (GF := GF) γ i none ∗
        frH γ i ∗ slX0 γ i) ∗ (cellH γ i none ∗ frH γ i ∗ trX γ i)))
    (fun {_ i} _ => antFltG_split γ i) $$ Hflts
  ihave ⟨Hfl1, Hfl2⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hflts
  ihave Hsl := BigSepL.bigSepL_sep_eqv.2 $$ [Harm Hdeps]
  · isplitl [Harm]; · iexact Harm
    iexact Hdeps
  ihave Hsl := BigSepL.bigSepL_sep_eqv.2 $$ [Hsl Hfl1]
  · isplitl [Hsl]; · iexact Hsl
    iexact Hfl1
  ihave Hsl := BigSepL.bigSepL_sep_eqv.2 $$ [Hsl Htas]
  · isplitl [Hsl]; · iexact Hsl
    iexact Htas
  ihave Hsl : [∗list] i ∈ γg.srvs, srvSlot (GF := GF) γ γa i (img0 γg.cv γg.g i) $$ [Hsl]
  · iapply BigSepL.bigSepL_mono ?_ $$ Hsl
    intro k' y _
    iintro ⟨⟨⟨Ha, Hd⟩, Hf⟩, Ht⟩
    iapply srvSlot_init
    iframe Ha Hd Hf Ht
  ihave Hlk : lkC (GF := GF) γ γg γg.srvs γa (init γg.srvs γg.g γg.cv) (durs (fun _ => bootV γg.g)) $$ [Hq2 Hsl]
  · unfold lkC
    iexists img0 γg.cv γg.g
    iframe Hq2 Hsl
    ipureintro
    intro j hj
    exact ⟨imgOk_init γg.srvs γg.g γg.cv j, imgD_boot γg.cv γg.g j (hall j hj)⟩
  ihave HX := antAt_intro (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx) (antSt0 cfg γg.srvs γg.g γg.cv) hpure $$ [Hc1 Htok Hcp Hall Hnodes Hlk Hlb]
  · isplitl [Hc1]; · iexact Hc1
    isplitl [Htok]; · iexact Htok
    isplitl [Hcp]; · iexact Hcp
    isplitr; · iexact Hall
    isplitl [Hlk]
    · unfold antLk
      isplitr; · iexact Hlb
      iexact Hlk
    iexact Hnodes
  imod inv_alloc antN E (antBody (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx)) $$ [HX] with #Hinv
  · inext
    unfold antBody
    iexists _
    iexact HX
  imodintro
  iframe HI
  isplitr
  · unfold antInv; iexact Hinv
  isplitl [Hc2]
  · iapply (show antG (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx) (List.replicate γg.srvs.length (W64 0, W64 0)) { state := init0 cfg } ⊢
        (antProto (antCtxOf (GF := GF) γ cfg γg γa fired linkMask hfx)).G (List.replicate γg.srvs.length (W64 0, W64 0)) { state := init0 cfg } from .rfl)
    unfold antG antInv
    isplitl [Hc2]; · iexact Hc2
    isplitr; · ipureintro; rfl
    iexact Hinv
  ihave Hp := (BigSepL.bigSepL_sep_eqv (l := γg.srvs)
    (Φ := fun _ i => iprop(isSrv γg i ∗ srvOwn γg i (initSrv γg.cv γg.g i) ∗ durView γg i (1 : Qp).half 0 ∗
      termCouple γg i (initSrv γg.cv γg.g i).term ∗ logCouple γg i (initSrv γg.cv γg.g i).log ∗
      cidxCouple γg i 0))
    (Ψ := fun _ i => imgQ (GF := GF) γg i (img0 γg.cv γg.g i))).2 $$ [Hsrvs Hq1]
  · isplitl [Hsrvs]; · iexact Hsrvs
    iexact Hq1
  ihave Hp := (BigSepL.bigSepL_sep_eqv (l := γg.srvs)
    (Φ := fun _ i => iprop((isSrv γg i ∗ srvOwn γg i (initSrv γg.cv γg.g i) ∗ durView γg i (1 : Qp).half 0 ∗
      termCouple γg i (initSrv γg.cv γg.g i).term ∗ logCouple γg i (initSrv γg.cv γg.g i).log ∗
      cidxCouple γg i 0) ∗ imgQ (GF := GF) γg i (img0 γg.cv γg.g i)))
    (Ψ := fun _ i => iprop(viewH (GF := GF) γ i (bootV γg.g) ∗ slotH γ i 0 false ∗ armH γa i none ∗
      monoNatAuthOwn (γ.tk i) (1 : Qp).half 0 ∗ ghostVar (γ.app i) 1 (0 : Nat)))).2
    $$ [Hp Htr]
  · isplitl [Hp]; · iexact Hp
    iexact Htr
  ihave Hp := BigSepL.bigSepL_sep_eqv.2 $$ [Hp Hties]
  · isplitl [Hp]; · iexact Hp
    iexact Hties
  ihave Hp := BigSepL.bigSepL_sep_eqv.2 $$ [Hp Hfl2]
  · isplitl [Hp]; · iexact Hp
    iexact Hfl2
  ihave Hp := BigSepL.bigSepL_sep_eqv.2 $$ [Hp HepX]
  · isplitl [Hp]; · iexact Hp
    iexact HepX
  iapply BigSepL.bigSepL_mono (fun {_ i} _ => ?_) $$ Hp
  unfold antSrvPkg
  iintro ⟨⟨⟨⟨⟨⟨H1, H2, H3, H4, H5, H6⟩, H7⟩, H8, H9, H10, H11, H12⟩, H13⟩, H14, H15, H16⟩, H17⟩
  iframe

end draw

/-! ## At a deployment -/

section deploy
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft.examples.hraftnet (sidsUpTo bootSrvs sidsUpTo_nodup sidsUpTo_ne_nil
  sidsUpTo_length srvsOkIn_bootSrvs srvVoters_bootSrvs)

/-- The run's raft protocol parameters at a well-formed deployment of `n` servers: the servers
`sidsUpTo n`, every one a bootstrap voter (`genesisOf (bootSrvs n)`), the configuration fixed. -/
def RunNames (D : hraft_ant.Deployment) (γg : GNames) : Prop :=
  γg.srvs = sidsUpTo D.cluster.ns ∧ γg.g = genesisOf (bootSrvs D.cluster.ns) ∧ γg.cv = cfgDec (sidsUpTo D.cluster.ns) ∧
    γg.cfgFixed = true

/-- The checker's servers are raft's, by name. -/
theorem checkCfg_server (D : hraft_ant.Deployment) :
    (hraft_ant.checkCfg D).server = setOf ((sidsUpTo D.cluster.ns).map nameOf) := by
  show setOf (hraft_ant.serverNames D) = _
  unfold hraft_ant.serverNames sidsUpTo
  rw [List.map_map]
  rfl

/-- **The start's part of the protocols** (no receipt), at a well-formed deployment `D`: raft's protocol
names with the run's parameters (`RunNames`: configuration fixed; helper rf: the clients' predicate on
commands `antCp`), its state before the invariant and its
operations' authority, and the report protocol's names at their start. -/
theorem antPre_start (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) :
    ⊢ |={⊤}=> ∃ (γg : GNames) (γ : AntNames) (γa : SID → GName), ⌜RunNames D γg⌝ ∗ ⌜γg.cp = antCp⌝ ∗
      opsAuth (GF := GF) γg ∅ ∗ allocPre γg ∗
      antPre γ γa γg.srvs (List.replicate D.cluster.ns (W64 0, W64 0)) (init0 (hraft_ant.checkCfg D))
        (bootV γg.g) := by
  have hns : D.cluster.ns ≤ 255 := hD.1.ns_le
  have hnd : (sidsUpTo D.cluster.ns).Nodup := sidsUpTo_nodup _ (by omega)
  imod alloc_names (GF := GF) ⊤ (sidsUpTo D.cluster.ns) (genesisOf (bootSrvs D.cluster.ns))
    (cfgDec (sidsUpTo D.cluster.ns)) hnd rfl true antCp with ⟨%γg, %h, Hops, Hpre⟩
  obtain ⟨hs, hg, hcv, hfx, hcp⟩ := h
  imod antPre_alloc (GF := GF) γg.srvs (by rw [hs]; exact hnd) (List.replicate D.cluster.ns (W64 0, W64 0))
    (init0 (hraft_ant.checkCfg D)) (bootV γg.g) with ⟨%γ, %γa, Hant⟩
  imodintro
  iexists γg, γ, γa
  iframe Hops Hpre Hant
  isplitr
  · ipureintro; exact ⟨hs, hg, hcv, hfx⟩
  · ipureintro; exact hcp

/-- **The draw at a deployment** (`ant_draw` at `RunNames`' parameters and `checkCfg D`). -/
theorem ant_draw_deploy (E : CoPset) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (γg : GNames)
    (γ : AntNames) (γa : SID → GName) (fired : SID → Write → IProp GF) (linkMask : CoPset)
    (hγ : RunNames D γg) :
    allocPre (GF := GF) γg ∗ receipt 2 ∗
      antPre γ γa γg.srvs (List.replicate D.cluster.ns (W64 0, W64 0)) (init0 (hraft_ant.checkCfg D))
        (bootV γg.g) ⊢
    |={E}=> Inv γg ∗ antInv (antCtxOf γ (hraft_ant.checkCfg D) γg γa fired linkMask hγ.2.2.2) ∗
      (antProto (antCtxOf γ (hraft_ant.checkCfg D) γg γa fired linkMask hγ.2.2.2)).G
        (List.replicate D.cluster.ns (W64 0, W64 0)) { state := init0 (hraft_ant.checkCfg D) } ∗
      [∗list] i ∈ γg.srvs, antSrvPkg (antCtxOf γ (hraft_ant.checkCfg D) γg γa fired linkMask hγ.2.2.2) γa i := by
  obtain ⟨hs, hg, hcv, hfx⟩ := hγ
  have hns : D.cluster.ns ≤ 255 := hD.1.ns_le
  have hlen : γg.srvs.length = D.cluster.ns := by rw [hs, sidsUpTo_length]
  have hsv : srvVoters (bootSrvs D.cluster.ns) = sidsUpTo D.cluster.ns := srvVoters_bootSrvs _
  have hn0 : 1 ≤ D.cluster.ns ∧ D.cluster.ns ≤ D.cluster.ns := ⟨hD.1.ns_pos, Nat.le_refl _⟩
  have hdec : γg.cv γg.g.data = γg.srvs := by
    rw [hcv, hg, hs]
    show cfgDec (sidsUpTo D.cluster.ns) (encodeServers (bootSrvs D.cluster.ns)) = sidsUpTo D.cluster.ns
    rw [cfgDec_encode _ _ (srvsOkIn_bootSrvs D.cluster.ns D.cluster.ns hn0 (by omega)), hsv]
  have hnd : γg.srvs.Nodup := by rw [hs]; exact sidsUpTo_nodup _ (by omega)
  have hall : ∀ j ∈ γg.srvs, j ∈ γg.cv γg.g.data := by
    intro j hj; rw [hdec]; exact hj
  have hcvv : cfgValid γg.srvs (γg.cv γg.g.data) := by
    rw [hdec]
    refine ⟨fun h => ?_, hnd, fun j hj => hj⟩
    have h1 := hlen
    rw [h, List.length_nil] at h1
    have := hD.1.ns_pos
    omega
  have h := ant_draw (GF := GF) E (hraft_ant.checkCfg D) γg γ γa fired linkMask hnd
    (by rw [hs]; exact sidsUpTo_ne_nil _) (by rw [hg]; rfl) (by rw [hg]; rfl) hcvv hfx hall
    (by rw [hs]; exact checkCfg_server D) rfl
  rw [hlen] at h
  exact h

end deploy

end HraftAnt
end EtcdGrove
end Perennial
