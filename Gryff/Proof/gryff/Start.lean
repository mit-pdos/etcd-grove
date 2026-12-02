/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Start.lean (run gryff-bump-1, lab master
915f964; notes/dsv-gryff.md), redesigned for `Net/`'s listeners and `examples/lib/remote`.

**The start** (`gryff_start`): from the registry (`regCtx`) and the kit's seven wildcard
listeners unset (`gryffLas`: the master's net/rpc listener `":7501"`, the replicas' peer-and-client
ports `":7502".."7504"`, their net/rpc listeners `":8502".."8504"`), the run's names `γ`, the
register's half at `0` (the far side's store's state: remote's pending library holds it), each
client machine's share and each server machine's share.

Proof (U6): allocate stage 2's names (`proto2_alloc`) and the protocol's (`proto_alloc`: Gryff's
ghost maps and lists at the initial state, `StartInit.lean`), the registry (`deploy_alloc`), the
rpc world built directly (its services `rpcServicesDef`, a fresh connection registry, HTTP's
handshake at every address: `worldOk` by `rfl`), the placers', Gryff's and the rpc registry's
invariants; set the replica ports' listener protocols (`lis_set_proto`, Gryff's wire protocols)
and the rpc listeners' (`RpcHttpAddr.rpcLisP_set`); split the shares machine by machine.

Port: the lab's address tokens, `addrs_set_proto` over every address and `rpcWorld_alloc` are
gone; `ProtoNames.placed` (the placers' invariant's placed map) is new; Gryff client ids' unused
connection elements are `none : Option Nat` (`idTok`).
-/
module

public import Gryff.Proof.gryff.Shares
public import Gryff.Proof.gryff.StartInit
public import Gryff.Proof.gryff.Proto2P.Init
public import Gryff.Proof.gryff.Proto2P.Ghost
public import GooseLang.Ext.Net.Decide

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net proto dsverify_lab.harness

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The listeners -/

section lis
variable [Perennial.gryff.model.GrN] [GryffCfg]

/-- The kit's wildcard listeners: the master's net/rpc listener, the replicas' ports, the
replicas' net/rpc listeners. -/
def gryffLas : List GoString :=
  masterRpcLis :: ((List.range model.nR).map (fun k => lisAddrOf (portAddr k)) ++
    (List.range model.nR).map replicaRpcLis)

/-- Two wildcard listeners with different ports take no address in common. -/
theorem lisAccepts_disj (l1 l2 : GoString)
    (h1 : (wildPort l1).isSome = true ∧ wildPort l1 = portOf l1)
    (h2 : (wildPort l2).isSome = true ∧ wildPort l2 = portOf l2)
    (hne : portOf l1 ≠ portOf l2) :
    ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a := by
  intro a ha hb
  have port : ∀ l, (wildPort l).isSome = true ∧ wildPort l = portOf l → lisAccepts l a →
      portOf a = portOf l := by
    intro l ⟨hs, he⟩ h
    rcases h with rfl | ⟨p, hw, hp⟩
    · rfl
    · rw [hp, ← he, hw]
  exact hne ((port l1 h1 ha).symm.trans (port l2 h2 hb))

/-- The addresses whose port the listeners `gryffLas` listen at, in their order. -/
def gryffWild : List GoString :=
  masterRpcAddr :: ((List.range model.nR).map portAddr ++ (List.range model.nR).map replicaRpcAddr)

theorem gryffLas_eq :
    gryffLas = gryffWild.map (fun w => go!":" ++ fmt.decimalNat (gryff_dist.portNat w)) := by
  unfold gryffLas gryffWild
  simp only [List.map_cons, List.map_append, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro k hk
    exact lisAddrOf_portAddr (List.mem_range.1 hk)
  · apply List.map_congr_left
    intro k hk
    exact replicaRpcLis_eq (List.mem_range.1 hk)

theorem gryffWild_wild : ∀ w ∈ gryffWild, w ∈ GryffCfg.cfgD.wildAddrs := by
  intro w hw
  unfold gryffWild at hw
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact master_wild
  · exact portAddr_wild hk
  · exact replicaRpcAddr_wild hk

theorem gryffWild_ok : ∀ w ∈ gryffWild, addrOk w = true :=
  fun w hw => GryffCfg.cfgWF.ok _ (GryffCfg.cfgD.wildAddrs_sub _ (gryffWild_wild w hw))

theorem gryffWild_nodup : gryffWild.Nodup := by
  unfold gryffWild
  rw [List.nodup_cons, List.nodup_append]
  simp only [List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and]
  refine ⟨⟨fun k hk h => master_ne_portAddr hk h.symm,
    fun k hk h => replicaRpcAddr_ne_master hk h⟩, ?_, ?_, ?_⟩
  · exact nodup_map_on' _ _ (fun i hi j hj h =>
      portAddr_inj (List.mem_range.1 hi) (List.mem_range.1 hj) h) List.nodup_range
  · exact nodup_map_on' _ _ (fun i hi j hj h =>
      replicaRpcAddr_inj (List.mem_range.1 hi) (List.mem_range.1 hj) h) List.nodup_range
  · intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact portAddr_ne_rpc hi hj e

theorem gryffLas_pairwise :
    gryffLas.Pairwise (fun l1 l2 => ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a) := by
  rw [gryffLas_eq, List.pairwise_map]
  refine gryffWild_nodup.imp_of_mem ?_
  intro w1 w2 h1 h2 hne
  exact wild_disj (gryffWild_wild _ h1) (gryffWild_wild _ h2) hne

theorem gryffLas_disj :
    ∀ a ∈ clientAddrs, ∀ la ∈ gryffLas, ¬ lisAccepts la a := by
  intro a ha la hla h
  rw [gryffLas_eq] at hla
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hla
  have e := wild_alone (gryffWild_wild w hw) (clientAddrs_all ha) (gryff_dist.wildPort_any _) h
  subst e
  unfold gryffWild at hw
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · exact client_ne_master ha h
  · exact client_ne_portAddr ha hk h.symm
  · exact client_ne_rpc ha hk h.symm

theorem listenOk_gryffLas : ∀ la ∈ gryffLas, listenOk la = true := by
  intro la hla
  rw [gryffLas_eq] at hla
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hla
  exact gryff_dist.listenOk_any (gryffWild_ok w hw)

end lis

/-! ## Generic plumbing -/

section ghost
variable {GF : BundledGFunctors} [AllG GF]
variable {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]

/-- Insert fresh keys `ps.map kf` (values `f p`) into a ghost map, getting their elements. -/
theorem ghost_map_insert_list {α : Type} (γn : GName) (kf : α → K) (f : α → V) :
    ∀ (ps : List α) (m : GMap K V), (ps.map kf).Nodup → (∀ p ∈ ps, m.lookup (kf p) = none) →
    (ghostMapAuth γn 1 m : IProp GF) ⊢ |==> ∃ m' : GMap K V, ghostMapAuth γn 1 m' ∗
      [∗list] p ∈ ps, ghostMapElem γn (kf p) (DFrac.own 1) (f p)
  | [], m, _, _ => by
    iintro H
    imodintro
    iexists m
    iframe H
    iapply BigSepL.bigSepL_nil.2; iempintro
  | p :: ps, m, hnd, hfr => by
    iintro H
    imod ghost_map_insert (kf p) (f p) (hfr p (by simp)) $$ H with ⟨H, Hp⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hfr' : ∀ q ∈ ps, (m.insert (kf p) (f p)).lookup (kf q) = none := by
      intro q hq
      have hne : kf p ≠ kf q := fun e => hnd.1 (e ▸ List.mem_map_of_mem hq)
      simp only [GMap.insert, hne, ite_false]
      exact hfr q (by simp [hq])
    imod ghost_map_insert_list γn kf f ps _ hnd.2 hfr' $$ H with ⟨%m', H, Hs⟩
    imodintro
    iexists m'
    iframe H
    iapply BigSepL.bigSepL_cons.2
    iframe Hp Hs

/-- Insert the keys `L` (values `f k`) into an empty ghost map, getting their elements; the map is
`L.foldr` of the inserts (stage 2's initial maps, `StartInit.lean`). -/
theorem ghost_map_insert_foldr (γn : GName) (f : K → V) :
    ∀ (L : List K), L.Nodup →
    (ghostMapAuth γn 1 (∅ : GMap K V) : IProp GF) ⊢ |==>
      (ghostMapAuth γn 1 (L.foldr (fun x m => GMap.insert x (f x) m) ∅) ∗
        [∗list] k ∈ L, ghostMapElem γn k (DFrac.own 1) (f k))
  | [], _ => by
    rw [List.foldr_nil]
    iintro H
    imodintro
    iframe H
    iapply BigSepL.bigSepL_nil.2; iempintro
  | x :: L, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.foldr_cons]
    iintro H
    imod ghost_map_insert_foldr γn f L hnd.2 $$ H with ⟨H, Hs⟩
    have hfr : (L.foldr (fun x m => GMap.insert x (f x) m) ∅).lookup x = none := by
      rw [foldr_insert_lookup f L x, if_neg hnd.1]
    imod ghost_map_insert x (f x) hfr $$ H with ⟨H, Hx⟩
    imodintro
    iframe H
    iapply BigSepL.bigSepL_cons.2
    iframe Hx Hs

/-- Allocate the keys below `n` into an empty ghost map of units, getting their elements. -/
theorem ghost_map_alloc_range (γn : GName) : ∀ n : Nat,
    (ghostMapAuth γn 1 (∅ : GMap Nat Unit) : IProp GF) ⊢ |==>
      (ghostMapAuth γn 1 (rangeMap n) ∗ [∗list] k ∈ List.range n, ghostMapElem γn k (DFrac.own 1) ())
  | 0 => by
    have e : rangeMap 0 = (∅ : GMap Nat Unit) := GMap.ext (fun u => by
      show (if u < 0 then some () else none) = none
      simp)
    rw [e, List.range_zero]
    iintro H
    imodintro
    iframe H
    iapply BigSepL.bigSepL_nil.2; iempintro
  | n + 1 => by
    iintro H
    imod ghost_map_alloc_range γn n $$ H with ⟨H, Hs⟩
    have hfr : (rangeMap n).lookup n = none := by
      show (if n < n then some () else none) = none
      simp
    imod ghost_map_insert n () hfr $$ H with ⟨H, Hn⟩
    have e : (rangeMap n).insert n () = rangeMap (n + 1) := GMap.ext (fun u => by
      show (if n = u then some () else (if u < n then some () else none)) =
        (if u < n + 1 then some () else none)
      by_cases h1 : n = u
      · subst h1; simp
      · rw [if_neg h1]
        by_cases h2 : u < n
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)])
    rw [e]
    imodintro
    iframe H
    rw [List.range_succ]
    iapply BigSepL.bigSepL_append.2
    iframe Hs
    iapply BigSepL.bigSepL_singleton.2; iexact Hn

end ghost

/-! ## The protocol's names -/

section names
variable [Perennial.gryff.model.GrN] [GryffCfg]

/-- The client ids' (client machine, generation) pairs. -/
def idPairs : List (Nat × Nat) :=
  (List.range nClients).flatMap (fun c => (List.range' 0 (5 - 0)).map (fun g => (c, g)))

/-- Client `c`'s `g`-th id, `c + nc * g`, determines `(c, g)`. -/
theorem gidNat_inj {nc c c' g g' : Nat} (hc : c < nc) (hc' : c' < nc)
    (h : c + nc * g = c' + nc * g') : c = c' ∧ g = g' := by
  have h1 : (c + nc * g) % nc = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have h2 : (c' + nc * g') % nc = c' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']
  have hcc : c = c' := by rw [← h1, ← h2, h]
  subst hcc
  refine ⟨rfl, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)

theorem idPairs_pairwise (R : Nat × Nat → Nat × Nat → Prop)
    (hR : ∀ c g c' g', c < nClients → c' < nClients → g < 5 → g' < 5 → (c, g) ≠ (c', g') →
      R (c, g) (c', g')) :
    idPairs.Pairwise R := by
  unfold idPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.nodup_range' (s := 0) (n := 5 - 0)).imp_of_mem ?_
    intro g g' hg hg' hne
    rw [List.mem_range'_1] at hg hg'
    exact hR c g c g' (List.mem_range.1 hc) (List.mem_range.1 hc) (by omega) (by omega)
      (fun e => hne (Prod.mk.inj e).2)
  · refine List.nodup_range.imp_of_mem ?_
    intro c c' hc hc' hne x hx y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range'_1] at hg hg'
    exact hR c g c' g' (List.mem_range.1 hc) (List.mem_range.1 hc') (by omega) (by omega)
      (fun e => hne (Prod.mk.inj e).1)

theorem gidNat_lt {c g : Nat} (hc : c < nClients) (hg : g < 5) : c + nClients * g < 2 ^ 31 := by
  have := nClients_le
  have : nClients * g ≤ nClients * 4 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem idPairs_gid_nodup : (idPairs.map (fun p => gid p.1 p.2)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine idPairs_pairwise _ (fun c g c' g' hc hc' hg hg' hne e => hne ?_)
  have l1 := gidNat_lt hc hg
  have l2 := gidNat_lt hc' hg'
  have e' : c + nClients * g = c' + nClients * g' := by
    unfold gid at e
    have := congrArg (fun w : w32 => sint.Z w) e
    simp only at this
    have a1 : sint.Z (W32 ((c + nClients * g : Nat) : Int)) = ((c + nClients * g : Nat) : Int) := by word
    have a2 : sint.Z (W32 ((c' + nClients * g' : Nat) : Int)) = ((c' + nClients * g' : Nat) : Int) := by word
    push_cast at a1 a2 this
    omega
  obtain ⟨h1, h2⟩ := gidNat_inj hc hc' e'
  rw [h1, h2]

theorem idPairs_turn_nodup :
    (idPairs.map (fun p => ((p.1 : Int) + nClients * (p.2 : Int)))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine idPairs_pairwise _ (fun c g c' g' hc hc' hg hg' hne e => hne ?_)
  have e' : c + nClients * g = c' + nClients * g' := by exact_mod_cast e
  obtain ⟨h1, h2⟩ := gidNat_inj hc hc' e'
  rw [h1, h2]

theorem idPairs_split {PROP : Type _} [BI PROP] (X : Nat → Nat → PROP) :
    ([∗list] p ∈ idPairs, X p.1 p.2) ⊢
      [∗list] c ∈ List.range nClients, [∗list] g ∈ List.range' 0 (5 - 0), X c g := by
  unfold idPairs
  rw [BigSepL.bigSepL_flatMap]
  refine BigSepL.bigSepL_mono (fun _ => ?_)
  rw [BigSepL.bigSepL_map]

end names

section budgets
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]

/-- `4 n + m` budget units are `4` for each of `n` client machines (and `m` more, dropped). -/
theorem budget_range (γp : ProtoNames) :
    ∀ n m : Nat, budget (GF := GF) γp (4 * n + m) ⊢ [∗list] _c ∈ List.range n, budget (GF := GF) γp 4
  | 0, m => by
    iintro -
    rw [List.range_zero]
    iapply BigSepL.bigSepL_nil.2; iempintro
  | n + 1, m => by
    rw [show 4 * (n + 1) + m = 4 + (4 * n + m) by omega, List.range_succ]
    iintro H
    icases budget_split γp 4 (4 * n + m) $$ H with ⟨B, H⟩
    iapply BigSepL.bigSepL_append.2
    isplitl [H]
    · iapply budget_range γp n m $$ H
    · iapply BigSepL.bigSepL_singleton.2; iexact B

end budgets

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- `n` fresh mono lists at `[]`, each in two halves. -/
theorem mono_list_alloc_halves (n : Nat) :
    ⊢@{IProp GF} |==> ∃ gs : List GName, ⌜gs.length = n⌝ ∗
      ([∗list] g ∈ gs, monoListAuthOwn g (1 : Qp).half ([] : List model.Ev)) ∗
      ([∗list] g ∈ gs, monoListAuthOwn g (1 : Qp).half ([] : List model.Ev)) := by
  induction n with
  | zero =>
    imodintro
    iexists ([] : List GName)
    isplitr
    · ipureintro; rfl
    isplit <;> (iapply BigSepL.bigSepL_nil.2; iempintro)
  | succ n ih =>
    imod ih with ⟨%gs, %hl, H1, H2⟩
    imod mono_list_own_alloc (GF := GF) ([] : List model.Ev) with ⟨%g, H, -⟩
    icases (monoList_halves (GF := GF) g ([] : List model.Ev)).1 $$ H with ⟨Ha, Hb⟩
    imodintro
    iexists g :: gs
    isplitr
    · ipureintro; simp [hl]
    isplitl [Ha H1]
    · iapply BigSepL.bigSepL_cons.2; iframe
    · iapply BigSepL.bigSepL_cons.2; iframe

/-- Stage 2's ghost state at the start (D9, D13, D14): the authorities of `gryffInv2Body` at the
initial state that stage 2 adds. -/
def inv2Init (γp : ProtoNames) : IProp GF :=
  iprop(tracesAuth γp (fun _ => ([] : List model.Ev)) ∗
    monoListAuthOwn γp.s2.hist 1 ([] : List pure.Label) ∗
    ghostMapAuth γp.s2.pred 1 preds0 ∗ ghostMapAuth γp.s2.nodePred 1 preds0 ∗
    ghostMapAuth γp.s2.budget 1 budget0 ∗ ghostMapAuth γp.s2.rxCur 1 cur0 ∗
    ghostMapAuth γp.s2.rx 1 (∅ : GMap (Nat × Nat × Nat) model.Msg) ∗
    ghostMapAuth γp.s2.reqs 1 (∅ : GMap OpId (Nat × RegInput w64)) ∗
    ghostMapAuth γp.s2.connRep 1 (∅ : GMap Nat Nat) ∗ ghostMapAuth γp.s2.claim 1 claims0)

/-- Stage 2's start resources: the replica ids' slots (to the registry's invariant,
`deploy_alloc`), the replica nodes' prediction and claim tokens (`replicaBootRes`), the 24 budget
units (`2 ^ 20`: 4 per client machine, for up to `2 ^ 18` of them), and the invariant's authorities (`inv2Init`). -/
def start2Res (γp : ProtoNames) : IProp GF :=
  iprop(([∗list] i ∈ List.range model.nR, predSlot γp i ∗ idSlotResN γp i) ∗
    ([∗list] k ∈ List.range model.nR, predTok γp k ∗ slotClaimTok γp k) ∗
    budget γp 1048576 ∗ inv2Init γp)

/-- Allocate stage 2's names (fresh ghost maps and lists at `inv2Init`'s values, with the
elements `start2Res` hands out). -/
theorem proto2_alloc :
    ⊢@{IProp GF} |==> ∃ s2 : Proto2Names, ∀ γp : ProtoNames, ⌜γp.s2 = s2⌝ -∗
      start2Res γp := by
  imod mono_list_alloc_halves (GF := GF) model.nR with ⟨%gs, %hgs, HT1, HT2⟩
  imod mono_list_own_alloc (GF := GF) ([] : List pure.Label) with ⟨%gh, Hh, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option (List w64)) with ⟨%gp, Hp⟩
  imod ghost_map_insert_foldr gp (fun _ => (none : Option (List w64))) (List.range model.nR)
    List.nodup_range $$ Hp with ⟨Hp, Hps⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option (List w64)) with ⟨%gn, Hn⟩
  imod ghost_map_insert_foldr gn (fun _ => (none : Option (List w64))) (List.range model.nR)
    List.nodup_range $$ Hn with ⟨Hn, Hns⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%gc, Hc⟩
  imod ghost_map_insert_foldr gc (fun _ => ()) (List.range model.nR) List.nodup_range $$ Hc
    with ⟨Hc, Hcs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%gb, Hb⟩
  imod ghost_map_alloc_range gb 1048576 $$ Hb with ⟨Hb, Hbs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat) (V := Nat) with ⟨%gcur, Hcur⟩
  imod ghost_map_insert_foldr gcur (fun _ => (0 : Nat)) curKeys curKeys_nodup $$ Hcur
    with ⟨Hcur, Hcurs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × Nat × Nat) (V := model.Msg)
    with ⟨%grx, Hrx⟩
  imod ghost_map_alloc_empty (GF := GF) (K := OpId) (V := Nat × RegInput w64)
    with ⟨%grq, Hrq⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%gcr, Hcr⟩
  imodintro
  let tr : Nat → GName := fun k => gs.getD k 0
  iexists ⟨gp, gn, gc, gb, tr, gh, gcur, grx, grq, gcr⟩
  iintro %γp %hγ
  have etr : ∀ k, γp.s2.trace k = gs.getD k 0 := by intro k; rw [hγ]
  have ep : γp.s2.pred = gp := by rw [hγ]
  have en : γp.s2.nodePred = gn := by rw [hγ]
  have ec : γp.s2.claim = gc := by rw [hγ]
  have eb : γp.s2.budget = gb := by rw [hγ]
  have eh : γp.s2.hist = gh := by rw [hγ]
  have ecur : γp.s2.rxCur = gcur := by rw [hγ]
  have erx : γp.s2.rx = grx := by rw [hγ]
  have erq : γp.s2.reqs = grq := by rw [hγ]
  have ecr : γp.s2.connRep = gcr := by rw [hγ]
  unfold start2Res inv2Init
  unfold predSlot predTok slotClaimTok budget
  rw [ep, en, ec, eb, eh, erx, erq, ecr]
  rw [show preds0 = List.foldr (fun x m => GMap.insert x (none : Option (List w64)) m) ∅
      (List.range model.nR) from rfl,
    show claims0 = List.foldr (fun x m => GMap.insert x () m) ∅ (List.range model.nR) from rfl,
    show budget0 = rangeMap 1048576 from rfl,
    show cur0 = List.foldr (fun x m => GMap.insert x (0 : Nat) m) ∅ curKeys from rfl]
  -- each replica id's trace half and its receiving cursors
  ihave Hcurs : [∗list] i ∈ List.range model.nR, [∗list] k ∈ List.range model.nR,
      ghostMapElem gcur (k, i) (DFrac.own 1) (0 : Nat) $$ [Hcurs]
  · unfold curKeys
    rw [BigSepL.bigSepL_flatMap]
    iapply (BigSepL.bigSepL_mono (fun {_ _} _ => by rw [BigSepL.bigSepL_map])) $$ Hcurs
  ihave HT1 : [∗list] i ∈ List.range model.nR,
      monoListAuthOwn (gs.getD i 0) (1 : Qp).half ([] : List model.Ev) $$ [HT1]
  · iapply (bigSepL_mono_len gs (List.range model.nR) (fun _ g => monoListAuthOwn (GF := GF) g
      (1 : Qp).half ([] : List model.Ev)) _ (by simp [hgs]) (fun i g j hg hj => by
        rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.1 hj).1; simpa using this)]
          at hj
        cases hj
        rw [List.getD_eq_getElem?_getD, hg]; exact .rfl)) $$ HT1
  isplitl [Hps HT1 Hcurs]
  · iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [Hps]
    · iexact Hps
    ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$HT1 $Hcurs]
    iapply (BigSepL.bigSepL_mono (fun {i x} hx => by
      have hi : x < model.nR := List.mem_range.1 (List.mem_of_getElem? hx)
      iintro ⟨Ht, Hc⟩
      iapply (idSlotResN_lt γp x hi).2
      unfold idSlotRes traceHalf rxCurTok
      rw [etr, ecur]
      iframe Ht
      iapply (bigSepL_mono_len (List.range model.nR) (List.finRange model.nR)
        (fun _ k => ghostMapElem (GF := GF) gcur (k, x) (DFrac.own 1) (0 : Nat)) _
        (by simp) (fun j k q hk hq => by
          rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.1 hk).1; simpa using this)]
            at hk
          cases hk
          obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hq
          have : q.val = j := by rw [← e]; simp
          rw [this])) $$ Hc)) $$ H
  isplitl [Hns Hcs]
  · iapply BigSepL.bigSepL_sep_eqv.2
    iframe Hns Hcs
  isplitl [Hbs]
  · iexists List.range 1048576
    iframe Hbs
    ipureintro; exact List.length_range
  ihave HT : tracesAuth γp (fun _ => ([] : List model.Ev)) $$ [HT2]
  · unfold tracesAuth
    iapply (bigSepL_mono_len gs (List.finRange model.nR) (fun _ g => monoListAuthOwn (GF := GF) g
      (1 : Qp).half ([] : List model.Ev)) _ (by simp [hgs]) (fun i g q hg hq => by
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hq
        have : q.val = i := by rw [← e]; simp
        rw [etr, this, List.getD_eq_getElem?_getD, hg]; exact .rfl)) $$ HT2
  rw [ecur]
  iframe

/-- Stage 1's names that `gryffInv2` shares, at the start: the register's invariant half at `0`,
the empty linearization and registrations, the client ids' turns and connections, the invariant's
half of the placers. -/
def inv1Init (γp : ProtoNames) : IProp GF :=
  iprop(ghostVar γp.reg (1 : Qp).half (W64 0) ∗
    monoListAuthOwn γp.lin 1 ([] : List (OpId × RegOutput w64)) ∗
    ghostMapAuth γp.ops 1 (∅ : GMap OpId OpInfo) ∗
    (∃ (mt : GMap Int (Int × Bool)) (mc : GMap w32 (Option Nat)),
      ghostMapAuth γp.turns 1 mt ∗ ghostMapAuth γp.conns 1 mc) ∗
    ghostMapAuth γp.placers (1 : Qp).half (∅ : GMap Nat Int))

/-- The ids' list of `gryffInv2Body` with no registered replica id. -/
theorem ids_none (γp : ProtoNames) (M : GMap Nat Nat) (hM : ∀ i, M.lookup i = none) :
    ⊢@{IProp GF} [∗list] i ∈ List.range model.nR,
      gryffInv2Body.match_1 (fun _ => IProp GF) (M.lookup i)
        (fun n => nodeIdIs γp n (W64 i)) (fun _ => iprop(True)) := by
  refine BigSepL.bigSepL_intro (P := iprop(emp)) (fun k x _ => ?_)
  rw [hM x]
  exact BI.true_intro

/-- Allocate the protocol's names at the initial state (stage 2's names `s2` given): Gryff's
invariant's stage-1 part, the client's half of the register, the empty node-id authority (for
`deploy_alloc`), the placers' other half and the placed map, and the client ids' and turns'
elements. -/
theorem proto_alloc (s2 : Proto2Names) :
    ⊢@{IProp GF} |==> ∃ γp : ProtoNames, ⌜γp.s2 = s2⌝ ∗ inv1Init γp ∗
      regHalf γp (W64 0) ∗
      ghostMapAuth (K := Nat) (V := w64) γp.nodeIds 1 ∅ ∗
      ghostMapAuth (K := Nat) (V := Int) γp.placers (1 : Qp).half ∅ ∗
      ghostMapAuth (K := Nat) (V := Unit) γp.placed 1 ∅ ∗
      [∗list] p ∈ idPairs, ghostMapElem γp.conns (gid p.1 p.2) (DFrac.own 1) (none : Option Nat) ∗
        ghostMapElem γp.turns ((p.1 : Int) + nClients * (p.2 : Int)) (DFrac.own 1) ((0 : Int), false) := by
  imod ghostVar_alloc (GF := GF) (W64 0) with ⟨%γreg, Hreg⟩
  icases (ghostVar_split_half γreg 1 (W64 0)).1 $$ Hreg with ⟨Hreg1, Hreg2⟩
  imod mono_list_own_alloc (GF := GF) ([] : List (OpId × RegOutput w64)) with ⟨%γlin, Hlin, -⟩
  imod mono_list_own_alloc (GF := GF) ([] : List ExecEntry) with ⟨%γex, -, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := PTag) (V := w64) with ⟨%γtv, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := w64 × PTag) with ⟨%γst, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat × PTag) (V := Unit) with ⟨%γlb, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := OpId) (V := OpInfo) with ⟨%γops, Hops⟩
  imod ghost_map_alloc_empty (GF := GF) (K := OpId) (V := Placement) with ⟨%γpl, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Int × Int) (V := InstAttrs) with ⟨%γin, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := List ExecEntry) with ⟨%γpr, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := w64) with ⟨%γni, Hni⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Int) with ⟨%γpc, Hpc⟩
  icases (ghostMapAuth_halves γpc (∅ : GMap Nat Int)).1 $$ Hpc with ⟨Hpc1, Hpc2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γpd, Hpd⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w32) (V := Option Nat) with ⟨%γcn, Hcn⟩
  imod ghost_map_insert_list γcn (fun p : Nat × Nat => gid p.1 p.2)
    (fun _ => (none : Option Nat)) idPairs ∅ idPairs_gid_nodup (fun _ _ => rfl) $$ Hcn
    with ⟨%mc, Hcn, Hcs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Int) (V := Int × Bool) with ⟨%γtu, Htu⟩
  imod ghost_map_insert_list γtu (fun p : Nat × Nat => ((p.1 : Int) + nClients * (p.2 : Int)))
    (fun _ => ((0 : Int), false)) idPairs ∅ idPairs_turn_nodup (fun _ _ => rfl) $$ Htu
    with ⟨%mt, Htu, Hts⟩
  imodintro
  iexists ⟨γreg, γlin, γtv, γst, γlb, γops, γin, γex, γpr, γtu, γni, γpl, γcn, γpc, γpd, s2⟩
  isplitr
  · ipureintro; rfl
  isplitr [Hreg2 Hni Hpc2 Hpd Hcs Hts]
  · unfold inv1Init
    iframe Hreg1 Hlin Hops Hpc1
    iexists mt, mc
    iframe Htu Hcn
  unfold regHalf
  iframe Hreg2 Hni Hpc2 Hpd
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe Hcs Hts

end alloc

/-! ## The start -/


section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [RA : RpcHttpAddr GF]

/-- Each element's update to a persistent proposition, over a list. -/
theorem bigSepL_fupd_pers {A : Type} (l : List A) (P Q : A → IProp GF) [∀ x, Persistent (Q x)] :
    □ (∀ x, ⌜x ∈ l⌝ → P x ={⊤}=∗ Q x) -∗ ([∗list] x ∈ l, P x) ={⊤}=∗ □ [∗list] x ∈ l, Q x := by
  induction l with
  | nil => iintro - -; imodintro; iintro !>; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro #Hf H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, H⟩
    imod Hf $$ %a %(List.mem_cons_self) Ha with #Qa
    imod ih $$ [] H with #Ql
    · iintro !> %x %hx Hx
      iapply Hf $$ %x %(List.mem_cons_of_mem a hx) Hx
    imodintro
    iintro !>
    iapply BigSepL.bigSepL_cons.2
    iframe Qa Ql


/-- The rpc world of the deployment's names: the deployment's services, the connection registry
`γw`, net/rpc's HTTP handshake at every address. -/
def gryffWorld (δ : DeployNames) (γp : ProtoNames) (γw : GName) : net.rpc.RpcWorld GF where
  SS := rpcServicesDef δ (regCarry γp)
  reg := γw
  hs := fun _ => net.rpc.connectReq net.rpc.defaultRPCPath
  hsAns := fun _ => net.rpc.connectAns

theorem gryffWorld_ok (δ : DeployNames) (γp : ProtoNames) (γw : GName) :
    worldOk (GF := GF) ⟨δ, γp, gryffWorld δ γp γw⟩ :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The start**: see the file header. -/
theorem gryff_start :
    ⊢ regCtx (Gg := G) -∗ ([∗list] la ∈ gryffLas, lisUnset la) ={⊤}=∗
      ∃ γ : GryffNames GF, regHalf γ.proto (W64 0) ∗
        ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
        ([∗list] i ∈ List.range (model.nR + 1), serverShare γ i) := by
  iintro #Hreg Hl
  imod proto2_alloc (GF := GF) with ⟨%s2, H2⟩
  imod (proto_alloc (GF := GF) s2) with ⟨%γp, %Hs2, Hi1, HregH, Hni, Hpc, Hpd, Hids⟩
  ihave H2 := H2 $$ %γp %Hs2
  iunfold start2Res at H2
  icases H2 with ⟨Hslots, Hnodes, Hbud, Hi2⟩
  imod deploy_alloc γp ⊤ $$ [Hni Hslots] with ⟨%δ, Hda, #Hdinv⟩
  · iframe Hni Hslots
  -- the rpc world's connection registry
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := net.rpc.RpcConnNames) with ⟨%γw, Hw⟩
  let W : net.rpc.RpcWorld GF := gryffWorld δ γp γw
  let γ : GryffNames GF := ⟨δ, γp, W⟩
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv (Gg := G) W) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    iexists ∅
    have hreg : W.reg = γw := rfl
    rw [hreg]
    iframe Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  -- the placers' invariant
  imod inv_alloc placersN ⊤ (placersInv γ) $$ [Hpc Hpd] with #Hpinv
  · inext
    unfold placersInv
    iexists ∅, ∅
    iframe Hpc Hpd
    isplitr
    · ipureintro; intro c; rfl
    iapply BigSepM.bigSepM_empty.2; iempintro
  -- Gryff's invariant
  unfold inv1Init inv2Init
  icases Hi1 with ⟨HregI, Hlin, Hops, ⟨%mt, %mc, Htu, Hcn⟩, HpcI⟩
  icases Hi2 with ⟨HT, Hh, HP, HNP, HB, Hcur, Hrx, Hrq, HcR, -⟩
  ihave #Hids0 := ids_none (GF := GF) γp (p2.inv0 mt mc).idNode (fun _ => rfl)
  imod inv_alloc gryffN ⊤ (gryffInv2Body γp) $$ [HregI Hlin Hops Htu Hcn HpcI HT Hh HP HNP
    HB Hcur Hrx Hrq HcR] with #Hginv
  · inext
    unfold gryffInv2Body
    iexists p2.inv0 mt mc
    simp only [p2.inv0]
    iframe HregI Hlin Hops Htu Hcn HpcI HT Hh HP HNP HB Hcur Hrx Hrq HcR Hids0
    isplitr
    · ipureintro; exact p2.facts_init mt mc
    iapply BigSepM.bigSepM_empty.2; iempintro
  ihave #Hsh : sharedInvs γ $$ []
  · unfold sharedInvs protoInvs gryffInv2
    iframe Hginv Hpinv HregW
  ihave #Hpi : □ protoInvs γ $$ []
  · iintro !>; unfold protoInvs gryffInv2; iframe Hginv Hpinv
  -- the listeners
  have hok : ∀ la ∈ gryffLas, listenOk la = true := listenOk_gryffLas
  have hhs : ∀ la : GoString, ∀ a, addrOk a = true ∧ lisAccepts la a →
      W.hs a = net.rpc.connectReq net.rpc.defaultRPCPath ∧ W.hsAns a = net.rpc.connectAns :=
    fun _ _ _ => ⟨rfl, rfl⟩
  iunfold gryffLas at Hl
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Lm, Hl⟩
  icases BigSepL.bigSepL_append.1 $$ Hl with ⟨Lp, Lr⟩
  simp only [BigSepL.bigSepL_map]
  imod RA.rpcLisP_set ⊤ W masterRpcLis _ _ (hok _ (by simp [gryffLas])) (hhs _)
    $$ Hreg HregW Lm with #HRm
  imod bigSepL_fupd_pers (GF := GF) (List.range model.nR)
    (fun k => lisUnset (Gg := G) (lisAddrOf (portAddr k))) (fun k => replicaLis γ k)
    $$ [] Lp with #HLs
  · iintro !> %k %hk Hu
    unfold replicaLis
    iapply lis_set_proto ⊤ (lisAddrOf (portAddr k)) (gryffWireP γ (portAddr k))
      (gryffWireQ γ (portAddr k)) (hok _ (by
        unfold gryffLas
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨k, hk, rfl⟩))))
      $$ Hreg Hu
  imod bigSepL_fupd_pers (GF := GF) (List.range model.nR)
    (fun k => lisUnset (Gg := G) (replicaRpcLis k))
    (fun k => RA.rpcLisP γ.rpc (replicaRpcLis k) (net.rpc.connectReq net.rpc.defaultRPCPath)
      net.rpc.connectAns) $$ [] Lr with #HRs
  · iintro !> %k %hk Hu
    iapply RA.rpcLisP_set ⊤ W (replicaRpcLis k) _ _
      (hok _ (by
        unfold gryffLas
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)))) (hhs _) $$ Hreg HregW Hu
  ihave #Hns : netShare γ $$ []
  · unfold netShare rpcLises
    iframe HLs HRm HRs
  -- the client machines' resources
  ihave Hids := idPairs_split (fun c g => iprop(ghostMapElem γp.conns (gid c g) (DFrac.own 1)
      (none : Option Nat) ∗
    ghostMapElem γp.turns ((c : Int) + nClients * (g : Int)) (DFrac.own 1) ((0 : Int), false)))
    $$ Hids
  ihave Hbuds := budget_range γp nClients (1048576 - 4 * nClients) $$ [Hbud]
  · rw [show 4 * nClients + (1048576 - 4 * nClients) = 1048576 by have := nClients_le; omega]
    iexact Hbud
  have hW := gryffWorld_ok (GF := GF) δ γp γw
  imodintro
  iexists γ
  iframe HregH
  isplitl [Hids Hbuds]
  · ihave Hcb : [∗list] c ∈ List.range nClients,
        (([∗list] g ∈ List.range' 0 (5 - 0), iprop(ghostMapElem γp.conns (gid c g) (DFrac.own 1)
          (none : Option Nat) ∗
          ghostMapElem γp.turns ((c : Int) + nClients * (g : Int)) (DFrac.own 1) ((0 : Int), false))) ∗
        budget γp 4) $$ [Hids Hbuds]
    · iapply BigSepL.bigSepL_sep_eqv.2
      iframe Hids Hbuds
    iapply BigSepL.bigSepL_impl $$ Hcb
    iintro !> %k %c %_ ⟨Hi, Hb⟩
    unfold clientNodeShare clientStartRes unusedIds idTok turnTok
    simp only [Nat.sub_zero]
    iframe Hi Hb Hns Hsh
  rw [List.range_succ_eq_map]
  iapply BigSepL.bigSepL_cons.2
  unfold serverShare
  isplitl [Hda]
  · iframe Hns Hsh
    simp only [↓reduceIte]
    unfold masterStartRes deployStartDef
    iframe Hda Hdinv
    ipureintro; exact hW
  rw [BigSepL.bigSepL_map]
  iapply BigSepL.bigSepL_impl $$ Hnodes
  iintro !> %i %k %_ ⟨P, C⟩
  rw [if_neg (Nat.succ_ne_zero k), show k.succ - 1 = k from rfl]
  iframe Hns Hsh
  unfold replicaStartRes deployRegResDef replicaBootRes
  iframe P C Hdinv
  ipureintro; exact hW

end start

end Perennial.gryff
