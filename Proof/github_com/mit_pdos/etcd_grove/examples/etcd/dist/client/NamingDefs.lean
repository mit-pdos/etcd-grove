/-
**The naming workload's ghost state** (#102 item 7, 2026-12-22). The workload is the only writer of the service's
keys, so the service's history (`nmUps`, from the shared KV's ghost value of the prefix) is the list `is` of the
workload's updates that took effect, in order: an append-only list at `N.log`. Before it sends an update `d` the
workload records, at `N.need`, the updates that had returned by then (`nmSent`), and gives the record to the update's
transaction, which leaves it in the invariant with `d` when it commits. So `d` takes effect at most once, and after
every update that had returned before it was sent (`nmSent_run`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingAU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingCheck
public import Perennial.Ghost.GhostMap

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist

def NmId.code : NmId → Nat × Nat
  | .add i => (0, i.val)
  | .repl i => (1, i.val)
  | .del i => (2, i.val)
  | .last => (3, 0)

theorem NmId.code_inj {d e : NmId} (h : d.code = e.code) : d = e := by
  cases d <;> cases e <;> simp only [NmId.code, Prod.mk.injEq] at h <;>
    first | rfl | (exact absurd h.1 (by decide)) | (exact congrArg _ (Fin.ext h.2))

instance NmId.countable : Pos.Countable NmId :=
  .ofInjective (fun d => Pos.Countable.encode d.code) (fun _ _ h => NmId.code_inj (Pos.encode_inj h))

/-- The workload's ghost names: the updates that took effect, and what each update sent waited for. -/
structure NmNames where
  log : GName
  need : GName

section pure
variable [GooseExts]

/-- The updates of `ops` that returned without an error. -/
def nmOks (ops : List (NmId × Bool)) : List NmId := (ops.filter Prod.snd).map Prod.fst

theorem mem_nmOks {ops : List (NmId × Bool)} {d : NmId} : d ∈ nmOks ops ↔ (d, true) ∈ ops := by
  simp [nmOks]

/-- The start's state: nothing under any prefix, now or before. -/
def nmStart (σ₀ : KVState) : Prop :=
  σ₀.compacted = 0 ∧ σ₀.base.kvs = [] ∧ ∀ cs ∈ σ₀.changes, cs = []

/-- **The records `M` of the updates sent, `ops`.** -/
structure NmRec (M : GMap NmId (List NmId)) (ops : List (NmId × Bool)) : Prop where
  nodup : (ops.map Prod.fst).Nodup
  dom : ∀ d, (∃ l, M !! d = some l) → d ∈ ops.map Prod.fst
  need : ∀ i d ok, ops[i]? = some (d, ok) → M !! d = some (nmOks (ops.take i))

theorem NmRec.nil : NmRec ∅ [] := by
  refine ⟨by simp, fun d ⟨l, h⟩ => ?_, fun i d ok h => ?_⟩
  · simp at h
  · simp at h

theorem NmRec.snoc {M : GMap NmId (List NmId)} {ops : List (NmId × Bool)} (h : NmRec M ops) {d : NmId}
    (hd : d ∉ ops.map Prod.fst) (ok : Bool) : NmRec (GMap.insert d (nmOks ops) M) (ops ++ [(d, ok)]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hxy hy; exact hd hx
  · rintro e ⟨l, he⟩
    rw [List.map_append, List.mem_append]
    by_cases hde : d = e
    · right; simp [hde]
    · rw [GMap.lookup_insert_ne _ _ hde] at he
      exact Or.inl (h.dom e ⟨l, he⟩)
  · intro i e ok' hi
    by_cases hlt : i < ops.length
    · rw [List.getElem?_append_left hlt] at hi
      have hne : d ≠ e := by
        rintro rfl
        exact hd (List.mem_map.2 ⟨_, List.mem_of_getElem? hi, rfl⟩)
      rw [GMap.lookup_insert_ne _ _ hne, List.take_append_of_le_length (by omega)]
      exact h.need i e ok' hi
    · have hz : i = ops.length := by
        have := (List.getElem?_eq_some_iff.1 hi).1
        simp only [List.length_append, List.length_singleton] at this; omega
      subst hz
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      rw [← hi.1, GMap.lookup_insert_eq, List.take_left' rfl]

/-- **What the records give of an order the updates took effect in.** -/
theorem NmRec.run {M : GMap NmId (List NmId)} {ops : List (NmId × Bool)} (h : NmRec M ops) {is : List NmId}
    (hs : NmSeq is) (hn : ∀ n d, is[n]? = some d → ∃ l, M !! d = some l ∧ ∀ e ∈ l, e ∈ is.take n) : NmRun ops is := by
  refine ⟨hs, h.nodup, ?_, ?_⟩
  · intro d hd
    obtain ⟨n, hd⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨l, hl, -⟩ := hn n d hd
    exact h.dom d ⟨l, hl⟩
  · intro n d hd i j ok e hi hji hj
    obtain ⟨l, hl, hin⟩ := hn n d hd
    rw [h.need i d ok hi] at hl
    apply hin
    rw [← Option.some.inj hl, mem_nmOks]
    rw [← List.getElem?_take_of_lt hji] at hj
    exact List.mem_of_getElem? hj

/-- A shorter history's updates are the first ones. -/
theorem nmUps_prefix {σ₀ σ σ' : KVState} (h : KVExt σ₀ σ) (h' : KVExt σ₀ σ') (hp : σ.changes <+: σ'.changes) :
    nmUps nmDir σ <+: nmUps nmDir σ' := by
  obtain ⟨t, ht⟩ := hp
  unfold nmUps pfxChs
  rw [← ht, chsFrom_append, List.map_append, h.1, h'.1]
  exact List.prefix_append _ _

theorem nmUps_start {σ₀ σ : KVState} (h0 : nmStart σ₀) (h : KVExt σ σ₀) : nmUps nmDir σ = [] := by
  have hz : ∀ cs ∈ σ.changes, cs = [] := fun cs hcs => h0.2.2 cs (h.2.2.subset hcs)
  unfold nmUps pfxChs
  rw [chsFrom_nil]
  · rfl
  · intro cs hcs c hc
    rw [hz cs hcs] at hc; simp at hc

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The service's history** is the updates `is` that took effect, each with its record. -/
def nmW (N : NmNames) (v : PfxV) : IProp GF :=
  iprop(∃ is : List NmId, monoListAuthOwn N.log 1 is ∗
    ⌜NmSeq is ∧ (v.2.map fun e => e.2.map chUp) = is.map NmId.ups⌝ ∗
    [∗list] n ↦ d ∈ is, ∃ l : List NmId, d ↪[N.need] l ∗ ⌜∀ e ∈ l, e ∈ is.take n⌝)

instance nmW_timeless (N : NmNames) (v : PfxV) : Timeless (nmW (GF := GF) N v) := by
  unfold nmW; infer_instance

/-- The workload's invariant, over its prefix's half. -/
def nmInv (N : NmNames) (γ : GName) : IProp GF :=
  inv (client.kvClientN .@ "nm") iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ nmW N v)

instance nmInv_persistent (N : NmNames) (γ : GName) : Persistent (nmInv (GF := GF) N γ) := by
  unfold nmInv; infer_instance

/-- **The updates sent, `ops`**, with their outcomes: those that returned without an error took effect. -/
def nmSent (N : NmNames) (ops : List (NmId × Bool)) : IProp GF :=
  iprop(∃ (M : GMap NmId (List NmId)) (l : List NmId), ghostMapAuth N.need 1 M ∗ monoListLbOwn N.log l ∗
    ⌜NmRec M ops ∧ ∀ d ∈ nmOks ops, d ∈ l⌝)

/-- What a committed update leaves its sender (persistent). -/
def nmDone (N : NmNames) (d : NmId) : IProp GF := iprop(∃ l, monoListLbOwn N.log l ∗ ⌜d ∈ l⌝)

instance nmDone_persistent (N : NmNames) (d : NmId) : Persistent (nmDone (GF := GF) N d) := by
  unfold nmDone; infer_instance

/-- **The workload's ghost state at the start.** -/
theorem nm_alloc (γ : GName) :
    ghostVar γ (1 : Qp).half pfxV0 ⊢ |={⊤}=> ∃ N, nmInv (GF := GF) N γ ∗ nmSent N [] := by
  iintro Hv
  imod (mono_list_own_alloc (GF := GF) ([] : List NmId)) with ⟨%γl, Hl, #Hlb⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := NmId) (V := List NmId)) with ⟨%γn, Hn⟩
  imod (inv_alloc (client.kvClientN .@ "nm") ⊤
    iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ nmW (GF := GF) ⟨γl, γn⟩ v)) $$ [Hv Hl] with #Hinv
  · inext
    iexists pfxV0
    iframe Hv
    iunfold nmW
    iexists []
    iframe Hl
    isplitl
    · ipureintro
      exact ⟨fun n d h => by simp at h, rfl⟩
    · iapply BigSepL.bigSepL_nil.2
      itrivial
  imodintro
  iexists ⟨γl, γn⟩
  isplitl []
  · iunfold nmInv; iexact Hinv
  iunfold nmSent
  iexists ∅, []
  iframe Hn Hlb
  ipureintro
  exact ⟨.nil, fun d h => by simp [nmOks] at h⟩

/-- **Sending the update `d`**: its record, and the transaction's atomic update; the rest waits for the outcome. -/
theorem nm_send (N : NmNames) (γk : KVNames) (γ γh : GName) (σ₀ : KVState) (h0 : nmStart σ₀)
    (ops : List (NmId × Bool)) (d : NmId) (hd : d ∉ ops.map Prod.fst) (hp : ∀ e ∈ d.pre, e ∈ nmOks ops) :
    ⊢ kvPfxHV (GF := GF) γk nmDir γ nmChOk γh σ₀ -∗ nmInv N γ -∗ nmSent N ops -∗ monoListLbOwn γh ([] : List (List mvcc.Change)) ==∗
      upsAU γk false (nmTxn d) (fun _ => nmDone N d) ∗
      ∀ ok : Bool, (if ok then nmDone N d else iprop(True)) -∗ nmSent N (ops ++ [(d, ok)]) := by
  iintro #Hpfx #Hinv Hs #Hl0
  iunfold nmSent at Hs
  icases Hs with ⟨%M, %l, Ha, #Hl, %HM⟩
  obtain ⟨HM, Hok⟩ := HM
  have hnone : M !! d = none := by
    cases h : M !! d with
    | none => rfl
    | some l => exact absurd (HM.dom d ⟨l, h⟩) hd
  imod (ghost_map_insert (GF := GF) (γ := N.need) d (nmOks ops) hnone) $$ Ha with ⟨Ha, He⟩
  imodintro
  isplitl [He]
  · iunfold upsAU
    isimp only [Bool.false_eq_true, intuitionisticallyIf]
    iunfold nmInv at Hinv
    iapply (kvPfxV_au1H γk nmDir γ nmChOk γh σ₀ "nm" (by decide) (nmW N) [] (kvOpStep (.txn (nmTxn d))) (nmTxn_local d)
      (nmTxn_chOk d) (fun _ => nmDone N d))
    iframe Hpfx Hinv Hl0
    iintro %σ %hσ Hh HW
    obtain ⟨-, hext, -, -⟩ := hσ
    iunfold nmW at HW
    icases HW with ⟨%is, Hlog, %his, His⟩
    obtain ⟨hseq, hups⟩ := his
    -- not committed before: its record is ours
    ihave %hnd : ⌜d ∉ is⌝ $$ [His He]
    · iintro %hm
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
      ihave ⟨H, -⟩ := (BigSepL.bigSepL_lookup_acc hn) $$ His
      icases H with ⟨%l', H, -⟩
      ihave %hne := ghostMapElem_ne N.need d d _ _ _ $$ He H
      exact absurd rfl hne
    ihave %hpre := mono_list_auth_lb_valid (GF := GF) N.log 1 is l $$ Hlog Hl
    have hin : ∀ e ∈ nmOks ops, e ∈ is := fun e he => hpre.2.subset (Hok e he)
    have hseq' : NmSeq (is ++ [d]) := hseq.snoc hnd fun e he => hin e (hp e he)
    have hbase : σ.base.kvs = [] := by rw [hext.2.1]; exact h0.2.1
    have hups' := nmUps_txn d σ hbase is hseq' hups
    imod (monoListAuthOwn_update_app (GF := GF) (γ := N.log) (l := is) [d]) $$ Hlog with ⟨Hlog, #Hlb⟩
    imod (monoListAuthOwn_update (GF := GF) (γ := γh) (l := σ.changes) (kvOpStep (.txn (nmTxn d)) σ).changes
      (by obtain ⟨-, -, new, hnew, -⟩ := (nmTxn_local d).2 σ; rw [hnew]; exact List.prefix_append _ _)) $$ Hh with ⟨Hh, -⟩
    imodintro
    iframe Hh
    isplitl
    · iunfold nmW
      iexists is ++ [d]
      iframe Hlog
      isplitl []
      · ipureintro; exact ⟨hseq', hups'⟩
      iapply BigSepL.bigSepL_snoc.2
      isplitl [His]
      · iapply (BigSepL.bigSepL_mono ?_) $$ His
        intro n e hn
        have hlt := (List.getElem?_eq_some_iff.1 hn).1
        iintro ⟨%l', H, %hl'⟩
        iexists l'
        iframe H
        ipureintro
        rw [List.take_append_of_le_length (by omega)]
        exact hl'
      · iexists nmOks ops
        iframe He
        ipureintro
        rw [List.take_left' rfl]
        exact hin
    · iunfold nmDone
      iexists is ++ [d]
      iframe Hlb
      ipureintro; simp
  · iintro %ok Hd
    iunfold nmSent
    cases ok with
    | false =>
      iexists _, l
      iframe Ha Hl
      ipureintro
      refine ⟨HM.snoc hd false, fun e he => ?_⟩
      rw [mem_nmOks] at he
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, or_false] at he
      exact Hok e (mem_nmOks.2 he)
    | true =>
      isimp only [↓reduceIte] at Hd
      iunfold nmDone at Hd
      icases Hd with ⟨%l', #Hl', %hd'⟩
      ihave %hc := mono_list_lb_valid (GF := GF) N.log l l' $$ Hl Hl'
      have hmem : ∀ e ∈ nmOks (ops ++ [(d, true)]), e ∈ nmOks ops ∨ e = d := by
        intro e he
        rw [mem_nmOks] at he ⊢
        simpa using he
      rcases hc with hc | hc
      · iexists _, l'
        iframe Ha Hl'
        ipureintro
        refine ⟨HM.snoc hd true, fun e he => ?_⟩
        rcases hmem e he with h | rfl
        · exact hc.subset (Hok e h)
        · exact hd'
      · iexists _, l
        iframe Ha Hl
        ipureintro
        refine ⟨HM.snoc hd true, fun e he => ?_⟩
        rcases hmem e he with h | rfl
        · exact Hok e h
        · exact hc.subset hd'

/-- **The clients' KV state has room**: its revision is far below the largest. -/
theorem etcdKV_room (γr : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σ : KVState) :
    ⊢ kvInv (GF := GF) γr γk -∗ etcdKV γk σ ={E}=∗ etcdKV γk σ ∗ ⌜kvRoom σ⌝ := by
  iintro #Hinv Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  rw [← Hag]
  exact kvRoom_model γk L Hok.2.2.2.2.2.2.2.1

/-- **The clients' KV state extends each of the past states `L`.** -/
theorem kvPast_leL (γr : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σ : KVState) (L : List KVState) :
    ⊢ kvInv (GF := GF) γr γk -∗ □ ([∗list] σ' ∈ L, client.kvPast γk σ') -∗ etcdKV γk σ ={E}=∗
      etcdKV γk σ ∗ ⌜∀ σ' ∈ L, KVExt σ' σ⌝ := by
  induction L with
  | nil =>
    iintro #Hkv #HL Hσ !>
    iframe Hσ
    ipureintro; intro σ' h; simp at h
  | cons σ1 L ih =>
    iintro #Hkv #HL Hσ
    icases BigSepL.bigSepL_cons.1 $$ HL with ⟨#H1, #HL'⟩
    imod (client.kvPast_leM γr γk E hE σ1 σ) $$ Hkv H1 Hσ with ⟨Hσ, %h1⟩
    imod ih $$ Hkv HL' Hσ with ⟨Hσ, %h2⟩
    imodintro
    iframe Hσ
    ipureintro
    intro σ' h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2⟩
    · exact h2 σ' h

/-- **The service's KV state `σ`**, its history the updates `is` that took effect. -/
structure NmNow (ops : List (NmId × Bool)) (σ : KVState) (is : List NmId) : Prop where
  comp : σ.compacted = 0
  base : σ.base.kvs = []
  room : σ.rev < 2 ^ 63
  ups : nmUps nmDir σ = is.map NmId.ups
  run : NmRun ops is
  oks : ∀ d ∈ nmOks ops, d ∈ is

/-- **The service now**: its history is a run of the updates sent, and extends that of every past state of `L`. -/
theorem nm_now (N : NmNames) (γk : KVNames) (γ γh : GName) (σ₀ : KVState) (h0 : nmStart σ₀) (γr : ServerRaftNames)
    (L : List KVState) (ops : List (NmId × Bool)) :
    ⊢ kvPfxHV (GF := GF) γk nmDir γ nmChOk γh σ₀ -∗ nmInv N γ -∗ kvInv γr γk -∗
      □ ([∗list] σ' ∈ L, client.kvPast γk σ') -∗ nmSent N ops ={⊤}=∗
      nmSent N ops ∗ ∃ σ is, ⌜NmNow ops σ is ∧ ∀ σ' ∈ L, KVExt σ' σ⌝ := by
  iintro #Hpfx #Hinv #Hkv #HL Hs
  iunfold nmSent at Hs
  icases Hs with ⟨%M, %l, Ha, #Hl, %HM⟩
  obtain ⟨HM, Hok⟩ := HM
  iunfold kvPfxHV at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, %Hps, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iunfold nmInv at Hinv
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hpvs, Hviews, Hh, %Hσok⟩
  imod (kvPast_leL γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ L) $$ Hkv HL Hσ with ⟨Hσ, %HL⟩
  imod (etcdKV_room γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ) $$ Hkv Hσ with ⟨Hσ, %Hroom⟩
  iinv Hinv with >Hw Hclosew
  icases Hw with ⟨%v, Hhalf, HW⟩
  ihave ⟨Hv, Hvs⟩ := (viewsP_acc qs i nmDir γ Hps.2.1 σ).1 $$ Hviews
  ihave %Hag := ghostVar_agree γ _ _ _ _ $$ Hhalf Hv
  ihave Hviews := (viewsP_acc qs i nmDir γ Hps.2.1 σ).2 $$ [Hv Hvs]
  · iframe Hv Hvs
  iunfold nmW at HW
  icases HW with ⟨%is, Hlog, %his, His⟩
  ihave %hpre := mono_list_auth_lb_valid (GF := GF) N.log 1 is l $$ Hlog Hl
  ihave %hall : ⌜∀ n d, is[n]? = some d → ∃ l, M !! d = some l ∧ ∀ e ∈ l, e ∈ is.take n⌝ $$ [Ha His]
  · iintro %n %d %hn
    ihave ⟨H, -⟩ := (BigSepL.bigSepL_lookup_acc hn) $$ His
    icases H with ⟨%l', H, %hl'⟩
    ihave %hlk := ghost_map_lookup $$ Ha H
    ipureintro
    exact ⟨l', hlk, hl'⟩
  imod Hclosew $$ [Hhalf Hlog His] with -
  · inext; iexists v; iframe Hhalf; iunfold nmW; iexists is; iframe Hlog His; ipureintro; exact his
  imod Hcloses $$ [Hσ Hpvs Hviews Hh] with -
  · inext; iexists σ; iframe Hσ Hpvs Hviews Hh; ipureintro; exact Hσok
  imodintro
  isplitl [Ha]
  · iunfold nmSent
    iexists M, l
    iframe Ha Hl
    ipureintro; exact ⟨HM, Hok⟩
  iexists σ, is
  ipureintro
  have hext := Hσok.1
  refine ⟨⟨hext.1.trans h0.1, by rw [hext.2.1]; exact h0.2.1, by unfold kvRoom at Hroom; omega, ?_,
    HM.run his.1 hall, fun d hd => hpre.2.subset (Hok d hd)⟩, HL⟩
  rw [← his.2, Hag]; rfl

end ghost
end etcd_dist_client
end EtcdGrove
end Perennial

end
