/-
`handlePropose`'s ghost step over `CSys` (the part `EpaxosStar/`'s own; as `Epaxos/`'s `GhostPropose.lean`):
the batch's fresh proposals (a client's op token and connection) enter the code-level system one by one
(`CStep.clientPropose`: `ep_clientProposeB`, their range premise `scanOk` read off the connection's input
premise `inPre`), the re-proposals' tokens are consumed, and `CStep.propose` is taken on the whole batch
with the `alive` the handler's broadcast reads (the caller's prophecy, the lead's decision (c′): one
broadcast, each peer read once). The ops' commands are not NONE (`cmdOf`), the re-proposals' by M2's
invariant (`hI`: `chanOps`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostStep
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Replica
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.CInv
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Kv

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Multisets as lists -/

theorem count_diff {α : Type} [DecidableEq α] (a : α) :
    ∀ (l t : List α), (l.diff t).count a = l.count a - t.count a
  | l, [] => by simp
  | l, b :: t => by
    rw [List.diff_cons, count_diff a (l.erase b) t, List.count_erase, List.count_cons]
    by_cases h : b = a
    · subst h; simp; omega
    · have : (b == a) = false := by simp [h]
      simp [this]

theorem subperm_of_count {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h : ∀ a, l₁.count a ≤ l₂.count a) : l₁.Subperm l₂ :=
  List.subperm_ext_iff.mpr (fun a _ => h a)

/-- The lookup of a list without repeated keys, one entry erased. -/
theorem lookup_erase_nodup : ∀ (l : List (Nat × Proposal WCmd)) (k : Nat) (p : Proposal WCmd),
    (l.map Prod.fst).Nodup → (k, p) ∈ l → ∀ k',
      (l.erase (k, p)).lookup k' = if k' = k then none else l.lookup k'
  | [], _, _, _, h, _ => by simp at h
  | (a, b) :: l0, k, p, hnd, hmem, k' => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases e : (a, b) = (k, p)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [List.erase_cons_head]
      by_cases hk : k' = a
      · subst hk; rw [if_pos rfl]; exact lookup_none_of_not_mem hnd.1
      · rw [if_neg hk]
        have : (k' == a) = false := by simp [hk]
        show List.lookup k' l0 = List.lookup k' ((a, b) :: l0)
        rw [List.lookup_cons, this]
    · have hmem' : (k, p) ∈ l0 := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.erase_cons_tail (by
        intro h; exact e (by simpa using h))]
      have ih := lookup_erase_nodup l0 k p hnd.2 hmem' k'
      have hak : a ≠ k := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem')
      by_cases hk : k' = a
      · subst hk
        rw [if_neg hak]
        unfold List.lookup; simp
      · have : (k' == a) = false := by simp [hk]
        rw [List.lookup_cons, this]
        simp only []
        rw [ih]
        by_cases h2 : k' = k
        · simp [h2]
        · rw [if_neg h2, if_neg h2, List.lookup_cons, this]

/-! ## The client's commands -/

/-- A client command meets `CStep.clientPropose`'s range premise. -/
theorem inPre_scanOk (inp : KvI) (h : inPre inp) : scanOk (cmdOf inp) := by
  cases inp with
  | get k =>
    have hne : opGET ≠ opSCAN := by decide
    exact fun hop => absurd hop hne
  | put k v =>
    have hne : opPUT ≠ opSCAN := by decide
    exact fun hop => absurd hop hne
  | scan k n =>
    intro _
    simp only [inPre] at h
    have hr := rangeKeys_scan k n (by omega)
    simp only [cmdOf]
    simp only [List.take_of_length_le (by simp [u64Le_length] : (u64Le n).length ≤ 8), u64Le_to_word]
    have hk : k.toInt = (k.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hkn : (k + n).toNat = k.toNat + n.toNat := by
      rw [BitVec.toNat_add]; omega
    have hkn' : (k + n).toInt = ((k.toNat + n.toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hkn]; split <;> omega
    simp only [sint.Z]; rw [hk, hkn']; omega

/-- A client command is not NONE. -/
theorem cmdOf_isNone (inp : KvI) : EpCmd.isNone (cmdOf inp) = false := by
  cases inp <;> simp [cmdOf, EpCmd.isNone] <;> decide

/-! ## The clients' proposals as code-level steps -/

/-- The `clientPropose` steps of the fresh proposals `F` at replica `i`. -/
def addOps (S : CSys) (i : Nat) (F : List (Proposal WCmd)) : CSys :=
  { S with ops := S.ops ++ F.map (fun p => (i, p)),
           proposeChan := upd S.proposeChan i (S.proposeChan i ++ F) }

theorem addOps_reach (i : Nat) (hi : i < nR) : ∀ (F : List (Proposal WCmd)) (S : CSys), CReachable S →
    (∀ p ∈ F, p.cid ∉ S.ops.map (·.2.cid)) → (F.map (·.cid)).Nodup → (∀ p ∈ F, scanOk p.cmd) →
    CReachable (addOps S i F)
  | [], S, hS, _, _, _ => by
    have : addOps S i [] = S := by simp [addOps]
    rw [this]; exact hS
  | p :: F, S, hS, hf, hnd, hsc => by
    have h1 : CReachable (addOps S i [p]) :=
      creachable_step hS (CStep.clientPropose S i p hi (hf p (by simp)) (hsc p (by simp)))
    have e : addOps S i (p :: F) = addOps (addOps S i [p]) i F := by
      simp [addOps]
    rw [e]
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine addOps_reach i hi F _ h1 (fun q hq => ?_) hnd.2 (fun q hq => hsc q (by simp [hq]))
    simp only [addOps, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, not_or]
    refine ⟨hf q (List.mem_cons_of_mem _ hq), fun h => hnd.1 ?_⟩
    rw [← h]; exact List.mem_map_of_mem hq

theorem netOk_congr {S S' : CSys} (hn : S'.core.net = S.core.net) (ho : S'.outbox = S.outbox)
    (fr to : Nat) (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat) :
    netOk S' fr to ws tags dl ↔ netOk S fr to ws tags dl := by
  unfold netOk; rw [hn, ho]

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- Consume one re-proposal token. -/
theorem chan_consume1 (γ : EpNames) (i : Nat) (c : List (Proposal WCmd)) (p : Proposal WCmd) :
    chanAuthB (GF := GF) γ i c -∗ chanTok γ i p ==∗ chanAuthB γ i (c.erase p) := by
  unfold chanAuthB
  iintro ⟨%M, %l, HM, %hM⟩ ⟨%k, Hk⟩
  obtain ⟨hlk, hnd, hsub⟩ := hM
  ihave %hl := ghost_map_lookup $$ HM Hk
  have hmem : (k, p) ∈ l := lookup_mem (by rw [← hlk]; exact hl)
  imod ghost_map_delete $$ HM Hk with HM
  imodintro
  iexists _, l.erase (k, p)
  iframe HM
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · intro k'
    rw [GMap.lookup_delete_iff, lookup_erase_nodup l k p hnd hmem k', hlk]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  · exact hnd.sublist ((List.erase_sublist).map _)
  · have hl : l.Perm ((k, p) :: l.erase (k, p)) := List.perm_cons_erase hmem
    have hm := hl.map Prod.snd
    simp only [List.map_cons] at hm
    have h1 : ((l.erase (k, p)).map Prod.snd).Perm ((l.map Prod.snd).erase p) := by
      have := hm.erase p
      simpa using this.symm
    exact h1.subperm.trans (hsub.erase p)

theorem chan_consume (γ : EpNames) (i : Nat) (T : List (Proposal WCmd)) :
    ∀ c, chanAuthB (GF := GF) γ i c -∗ ([∗list] p ∈ T, chanTok γ i p) ==∗ chanAuthB γ i (c.diff T) := by
  induction T with
  | nil => intro c; iintro H -; imodintro; simp; iexact H
  | cons p T ih =>
    intro c
    iintro H Ht
    ihave ⟨Hp, Ht⟩ := BigSepL.bigSepL_cons.1 $$ Ht
    imod chan_consume1 γ i c p $$ H Hp with H
    rw [List.diff_cons]
    iapply ih $$ H Ht

/-- The batch, split into its fresh proposals and its re-proposals. -/
theorem batch_split (γ : EpNames) (i : Nat) (A : Proposal WCmd → IProp GF) :
    ∀ (batch : List (Proposal WCmd)), ([∗list] p ∈ batch, A p ∨ inChanB γ i p) ⊢
      ∃ F T : List (Proposal WCmd), ⌜batch.Perm (F ++ T)⌝ ∗ ([∗list] p ∈ F, A p) ∗
        [∗list] p ∈ T, inChanB γ i p
  | [] => by
    iintro -; iexists [], []
    isplitr; · ipureintro; simp
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | p :: ps => by
    iintro H
    ihave ⟨Hp, Hs⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave ⟨%F, %T, %hp, HF, HT⟩ := batch_split γ i A ps $$ Hs
    icases Hp with (Hp | Hp)
    · iexists p :: F, T
      isplitr; · ipureintro; exact List.Perm.cons p hp
      iframe HT
      iapply BigSepL.bigSepL_cons.2
      iframe
    · iexists F, p :: T
      isplitr
      · ipureintro
        exact (List.Perm.cons p hp).trans List.perm_middle.symm
      iframe HF
      iapply BigSepL.bigSepL_cons.2
      iframe

/-- The fresh proposals' commands are their connections' inputs', which meet the premise. -/
theorem fresh_vals (γ : EpNames) (F : List (Proposal WCmd)) :
    ([∗list] p ∈ F, opTok (GF := GF) γ p.cid ∗ ∃ (c : w64) (inp : KvI), clientConn γ p.cid c inp ∗
      ⌜p.cmd = cmdOf inp⌝) -∗
    ⌜∀ p ∈ F, ∃ inp : KvI, inPre inp ∧ p.cmd = cmdOf inp⌝ := by
  induction F with
  | nil => iintro -; ipureintro; simp
  | cons p F ih =>
    iintro H
    ihave ⟨⟨-, %c, %inp, Hc, %hc⟩, Hs⟩ := BigSepL.bigSepL_cons.1 $$ H
    iunfold clientConn at Hc
    icases Hc with ⟨%hpre, -⟩
    ihave %hs := ih $$ Hs
    ipureintro
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨inp, hpre, hc⟩
    · exact hs p' hp'

/-- The invariant's ops' commands are their connections' inputs'. -/
theorem ops_vals (γ : EpNames) (ops : List (Nat × Proposal WCmd)) :
    ([∗list] o ∈ ops, connFresh o.2.cid true ∗
      ∃ (c : w64) (inp : KvI), clientConn (GF := GF) γ o.2.cid c inp ∗ ⌜o.2.cmd = cmdOf inp⌝) -∗
    ⌜∀ o ∈ ops, ∃ inp : KvI, inPre inp ∧ o.2.cmd = cmdOf inp⌝ := by
  induction ops with
  | nil => iintro -; ipureintro; simp
  | cons o os ih =>
    iintro H
    ihave ⟨⟨-, %c, %inp, Hc, %hc⟩, Hs⟩ := BigSepL.bigSepL_cons.1 $$ H
    iunfold clientConn at Hc
    icases Hc with ⟨%hpre, -⟩
    ihave %hs := ih $$ Hs
    ipureintro
    intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact ⟨inp, hpre, hc⟩
    · exact hs o' ho'

/-- The fresh proposals' op tokens: their ids are new and distinct. -/
theorem fresh_ids (γ : EpNames) (S : CSys) (F : List (Proposal WCmd)) (B : Proposal WCmd → IProp GF) :
    ([∗list] o ∈ S.ops, connFresh o.2.cid true ∗
      ∃ (c : w64) (inp : KvI), clientConn γ o.2.cid c inp ∗ ⌜o.2.cmd = cmdOf inp⌝) -∗
    ([∗list] p ∈ F, opTok γ p.cid ∗ B p) -∗
    ⌜(∀ p ∈ F, p.cid ∉ S.ops.map (·.2.cid)) ∧ (F.map (·.cid)).Nodup⌝ := by
  induction F with
  | nil => iintro - -; ipureintro; simp
  | cons p F ih =>
    iintro Hops H
    ihave ⟨⟨Hp, -⟩, Hs⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave %hs := ih $$ Hops Hs
    ihave %h1 : ⌜p.cid ∉ S.ops.map (·.2.cid)⌝ $$ [Hops Hp]
    · iintro %hm
      obtain ⟨o, ho, hoc⟩ := List.mem_map.mp hm
      ihave ⟨⟨Ho, -⟩, -⟩ := BigSepL.bigSepL_mem_acc ho $$ Hops
      rw [hoc, opTok_unseal]; unfold opTokDef
      iapply (connFresh_excl (Gg := G) p.cid true)
      iframe
    ihave %h2 : ⌜p.cid ∉ F.map (·.cid)⌝ $$ [Hs Hp]
    · iintro %hm
      obtain ⟨q, hq, hqc⟩ := List.mem_map.mp hm
      ihave ⟨⟨Hq, -⟩, -⟩ := BigSepL.bigSepL_mem_acc hq $$ Hs
      rw [hqc]
      iapply opTok_excl $$ Hp Hq
    ipureintro
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact hs.1 q hq
    · simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨h2, hs.2⟩

/-- Replace replica `i`'s channel in the authority (nothing else of `i` tracked changes). -/
theorem sysAuthB_chan_set (γ : EpNames) (S S' : CSys) (i : Nat) (hi : i < nR)
    (hrest : ∀ j, j ≠ i → sameAt S S' j) (hrep : S'.core.rs i = S.core.rs i)
    (hob : S'.outbox i = S.outbox i)
    (hcur : S'.execCur i = S.execCur i) (hidx : S'.execIdx i = S.execIdx i)
    (hlog : S'.execLog i = S.execLog i) (heut : S'.execedUpTo i = S.execedUpTo i) :
    sysAuthB (GF := GF) γ S -∗ (chanAuthB γ i (S.proposeChan i) ==∗ chanAuthB γ i (S'.proposeChan i)) ==∗
      sysAuthB γ S' := by
  iintro Ha Hupd
  ihave ⟨Hi, Hclose⟩ := sysAuthB_acc γ S i hi $$ Ha
  iunfold sysAuthRepB at Hi
  icases Hi with ⟨HL, Hob, Hcu, Hch, Hex⟩
  imod Hupd $$ Hch with Hch
  imodintro
  iapply Hclose $$ %S' %hrest
  iunfold sysAuthRepB
  rw [hrep, hob, hcur, hidx, hlog, show eutOf S' i = eutOf S i by unfold eutOf; rw [heut]]
  iframe

/-- The system after `handlePropose`'s channel and owner updates (`CSys.propose`'s `S2`). -/
def proposeMid (S : CSys) (i : Nat) (batch : List (Proposal WCmd)) : CSys :=
  let σ := S.core.rs i
  let S1 := { S with proposeChan := upd S.proposeChan i ((S.proposeChan i).diff batch) }
  if CSys.rowFull σ then S1 else { S1 with owner := upd S1.owner (CSys.newInst σ) (some batch) }

theorem proposeMid_fields (S : CSys) (i : Nat) (batch : List (Proposal WCmd)) :
    (proposeMid S i batch).core = S.core ∧ (proposeMid S i batch).outbox = S.outbox ∧
    (proposeMid S i batch).execCur = S.execCur ∧ (proposeMid S i batch).execIdx = S.execIdx ∧
    (proposeMid S i batch).proposeChan = upd S.proposeChan i ((S.proposeChan i).diff batch) ∧
    (proposeMid S i batch).gexec = S.gexec ∧ (proposeMid S i batch).fired = S.fired ∧
    (proposeMid S i batch).ops = S.ops ∧ (proposeMid S i batch).execLog = S.execLog ∧
    (proposeMid S i batch).execedUpTo = S.execedUpTo := by
  unfold proposeMid; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem propose_eq (S : CSys) (i : Nat) (alive : Nat → Bool) (batch : List (Proposal WCmd)) :
    S.propose i alive batch =
      (proposeMid S i batch).handle ((proposeMid S i batch).core.apply i
        (hPropose (S.core.rs i) alive batch).1 (hPropose (S.core.rs i) alive batch).2) i
        (hPropose (S.core.rs i) alive batch).2 := by
  unfold CSys.propose proposeMid; dsimp only; split <;> rfl

/-- **`handlePropose`** (the bodies' form): each proposal of the batch is fresh (a client's op token,
its connection and command) or a re-proposal (its channel token); `alive` is what the handler's
broadcast reads. The fresh ones enter the code-level system (`CStep.clientPropose`), then
`CStep.propose` on the whole batch. -/
theorem ep_proposeB (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (γ : EpNames) (N : Namespace)
    (E : CoPset) (i : Nat) (σ : RS) (alive : Nat → Bool) (batch : List (Proposal WCmd))
    (hE : ↑N ⊆ E) (hi : i < nR) (hb : batch ≠ []) (hfull : CSys.rowFull σ → batch.length = 1) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ repIdleB γ i -∗
      ([∗list] p ∈ batch, iprop((opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI),
        clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) ∨ inChanB γ i p)) -∗ £ 1 ={E}=∗
      ⌜∀ p ∈ batch, ∃ inp : KvI, inPre inp ∧ p.cmd = cmdOf inp⌝ ∗
      repFragB γ i (hPropose σ alive batch).1 ∗ outsOkB γ i (hPropose σ alive batch).2 := by
  iintro #Hinv Hf Hidle Hbatch Hlc
  ihave ⟨%F, %T, %hperm, HF, HT⟩ := batch_split γ i _ batch $$ Hbatch
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  ihave %hσ := sysAuthB_rep γ S i σ hi $$ Ha Hf
  ihave %hT := inChan_subB γ S i T $$ Ha HT
  ihave %hfr := fresh_ids γ S F _ $$ Hops HF
  ihave %hopsV := ops_vals γ S.ops $$ Hops
  ihave %hFv := fresh_vals γ F $$ HF
  have hC := ExecOrd.cInv_reachable hI hR
  have hvals : ∀ p ∈ batch, ∃ inp : KvI, inPre inp ∧ p.cmd = cmdOf inp := by
    intro p hp
    rcases List.mem_append.mp (hperm.mem_iff.mp hp) with hp | hp
    · exact hFv p hp
    · exact hopsV _ (hC.2.chanOps i p (hT.subset hp))
  subst hσ
  -- the clients' proposals
  have hRm : CReachable (addOps S i F) := addOps_reach i hi F S hR hfr.1 hfr.2
    (fun p hp => by obtain ⟨inp, h1, h2⟩ := hFv p hp; rw [h2]; exact inPre_scanOk inp h1)
  let Sm := addOps S i F
  have hcnt : ∀ a, batch.count a = F.count a + T.count a := fun a => by
    rw [hperm.count_eq, List.count_append]
  have hsub : batch.Subperm (Sm.proposeChan i) := by
    apply subperm_of_count; intro a
    simp only [Sm, addOps, upd_same, List.count_append]
    have := hT.count_le a
    rw [hcnt]; omega
  have hnone : ∀ p ∈ batch, EpCmd.isNone p.cmd = false := fun p hp => by
    obtain ⟨inp, -, h⟩ := hvals p hp; rw [h]; exact cmdOf_isNone inp
  -- the channel: the re-proposals' tokens consumed
  let S2 := proposeMid Sm i batch
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := proposeMid_fields Sm i batch
  ihave HT := inChan_toks (GF := GF) γ i T $$ HT
  imod sysAuthB_chan_set γ S S2 i hi (fun j hj => ⟨by rw [e1]; rfl, by rw [e2]; rfl, by rw [e3]; rfl,
      by rw [e4]; rfl, by rw [e5]; simp [Sm, addOps, upd_other _ _ _ _ hj], by rw [e9]; rfl,
      by rw [e10]; rfl⟩)
      (by rw [e1]; rfl) (by rw [e2]; rfl) (by rw [e3]; rfl) (by rw [e4]; rfl) (by rw [e9]; rfl)
      (by rw [e10]; rfl) $$ Ha [HT] with Ha
  · iintro Hch
    imod chan_consume γ i T _ $$ Hch HT with Hch
    imodintro
    iapply chanAuthB_mono γ i _ _ ?_ $$ Hch
    rw [e5, upd_same]
    apply subperm_of_count; intro a
    simp only [Sm, addOps, upd_same, count_diff, List.count_append]
    rw [hcnt]; omega
  -- the replica's step
  have hσ2 : S2.core.rs i = S.core.rs i := by rw [e1]; rfl
  imod ghost_handleB γ S2 i (S.core.rs i) (hPropose (S.core.rs i) alive batch).1
    (hPropose (S.core.rs i) alive batch).2 hi
    (Mono.hPropose (Mono.refl _) alive batch).crt $$ Ha Hf Hidle with ⟨%hpre, Ha, Hf, Ho⟩
  have hidle : Sm.idle i := by
    show Sm.execCur i = []; rw [← e3]; exact hpre.2.1
  have hstep : CStep Sm (Sm.propose i alive batch) :=
    CStep.propose Sm i alive batch hi hidle hb hsub hfull hnone
  have hR' := creachable_step hRm hstep
  rw [propose_eq, e1] at hR'
  imod Hclose $$ [Ha Hkv Hfired Hn Hops HF] with -
  · inext
    iunfold epInvB
    iexists _
    iframe Ha
    isplitr; · ipureintro; rw [e1]; exact hR'
    rw [show (S2.handle (S2.core.apply i (hPropose (S.core.rs i) alive batch).1
        (hPropose (S.core.rs i) alive batch).2) i (hPropose (S.core.rs i) alive batch).2).kv = S.kv
        by unfold CSys.kv; rw [show (S2.handle _ i _).gexec = S2.gexec from rfl, e6]; rfl,
      show (S2.handle (S2.core.apply i (hPropose (S.core.rs i) alive batch).1
        (hPropose (S.core.rs i) alive batch).2) i (hPropose (S.core.rs i) alive batch).2).fired = S.fired
        by rw [show (S2.handle _ i _).fired = S2.fired from rfl, e7]; rfl,
      show (S2.handle (S2.core.apply i (hPropose (S.core.rs i) alive batch).1
        (hPropose (S.core.rs i) alive batch).2) i (hPropose (S.core.rs i) alive batch).2).ops =
        S.ops ++ F.map (fun p => (i, p))
        by rw [show (S2.handle _ i _).ops = S2.ops from rfl, e8]; rfl,
      netInvB_congr_iff γ (fun fr to ws tags dl =>
        (netOk_handle_apply S2 i _ _ fr to ws tags dl).trans
          (netOk_congr (S := S) (by rw [e1]; try rfl) (by rw [e2]; try rfl) fr to ws tags dl))]
    iframe Hkv Hfired Hn
    iapply BigSepL.bigSepL_append.2
    iframe Hops
    rw [BigSepL.bigSepL_map]
    iapply BigSepL.bigSepL_mono ?_ $$ HF
    intro _ p _
    rw [opTok_unseal]; unfold opTokDef
    exact .rfl
  imodintro
  iframe Hf Ho
  ipureintro; exact hvals

/-- A client's proposal alone, without `handlePropose` (`CStep.clientPropose`): its op token and
connection go into the invariant, the channel gets the proposal, whose re-proposal token is minted. -/
theorem ep_clientProposeB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (p : Proposal WCmd)
    (hE : ↑N ⊆ E) (hi : i < nR) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗
      (opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI), clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) -∗
      £ 1 ={E}=∗ inChanB γ i p := by
  iintro #Hinv Hp Hlc
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  ihave Hp1 : [∗list] q ∈ [p], iprop(opTok γ q.cid ∗ ∃ (c : w64) (inp : KvI),
      clientConn γ q.cid c inp ∗ ⌜q.cmd = cmdOf inp⌝) $$ [Hp]
  · iapply BigSepL.bigSepL_cons.2; iframe Hp; iapply BigSepL.bigSepL_nil.2; iempintro
  ihave %hfr := fresh_ids γ S [p] _ $$ Hops Hp1
  ihave %hv := fresh_vals γ [p] $$ Hp1
  obtain ⟨inp, hpre, hcmd⟩ := hv p (by simp)
  let S' := addOps S i [p]
  have hR' : CReachable S' := addOps_reach i hi [p] S hR hfr.1 hfr.2
    (fun q hq => by simp at hq; subst hq; rw [hcmd]; exact inPre_scanOk inp hpre)
  ihave ⟨Hi, Hcl⟩ := sysAuthB_acc γ S i hi $$ Ha
  iunfold sysAuthRepB at Hi
  icases Hi with ⟨HL, Hob, Hcu, Hch, Hex⟩
  imod chan_mint1 γ i (S.proposeChan i) p $$ Hch with ⟨Hch, Htok⟩
  ihave Ha := Hcl $$ %S' %(fun j hj => ⟨rfl, rfl, rfl, rfl, by simp [S', addOps, upd_other _ _ _ _ hj],
    rfl, rfl⟩)
  ihave Ha := Ha $$ [HL Hob Hcu Hch Hex]
  · iunfold sysAuthRepB
    rw [show S'.proposeChan i = S.proposeChan i ++ [p] by simp [S', addOps],
      show S'.core = S.core from rfl, show S'.outbox = S.outbox from rfl,
      show S'.execCur = S.execCur from rfl, show S'.execIdx = S.execIdx from rfl,
      show S'.execLog = S.execLog from rfl, show eutOf S' i = eutOf S i from rfl]
    iframe
  imod Hclose $$ [Ha Hkv Hfired Hn Hops Hp1] with -
  · inext
    iunfold epInvB
    iexists S'
    iframe Ha
    isplitr; · ipureintro; exact hR'
    rw [show S'.kv = S.kv from rfl, show S'.fired = S.fired from rfl,
      show S'.ops = S.ops ++ [p].map (fun q => (i, q)) from rfl,
      netInvB_congr_iff γ (netOk_congr (S := S) (S' := S') rfl rfl)]
    iframe Hkv Hfired Hn
    iapply BigSepL.bigSepL_append.2
    iframe Hops
    rw [BigSepL.bigSepL_map]
    iapply BigSepL.bigSepL_mono ?_ $$ Hp1
    intro _ q _
    rw [opTok_unseal]; unfold opTokDef
    exact .rfl
  imodintro
  iunfold inChanB
  isplitr; · ipureintro; exact hi
  iexact Htok

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
