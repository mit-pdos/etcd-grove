/-
**The clients' adapter with an application's resource** (#102 item 14, step D). `kmInv γ` (`EtcdModelKV.lean`) keeps a
pure property of the KV's changes (`γ.W`). An application whose property depends on who writes needs ghost state too:
`kmInvR γ R` keeps, beside `γ.W`, a resource `R` of the changes. Lean-first (no Rocq counterpart).

* `kmReads γ` (persistent): all that reading over the adapter needs, that is the read update after a revision seen and
  `γ.W` of the state read. Both `kmInv` (`kmReads_of_km`) and `kmInvR` (`kmReads_of_kmR`) give it, so a client's
  read-only method is specified once.
* `kmR_write_au`: the write update, fired at most once. The writer hands in a resource `P`, the update steps `R` with
  it and hands out `X`. If the update never fires, `X` is not given, and `P` stays with the update.
* `kmR_acc`: the resource opened outside a KV operation.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.KMLease
public import Proof.go_etcd_io.etcd.client.v3.WatchApiLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open Iris Iris.BI Iris.ProofMode mvcc txn

set_option linter.unusedSectionVars false

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The adapter's invariant with a resource** `R` of the KV's changes (`kmInv`'s, and `R`). -/
def kmInvR (γ : KMNames) (R : List (List Change) → IProp GF) : IProp GF :=
  iprop(∃ γs : GName, kvHalfAt γ.kv γs ∗ inv kmN iprop(∃ (σ : KVState) (m : GMap Nat Unit),
    ghostVar γs (1 : Qp).half σ ∗ monoListAuthOwn γ.ch 1 σ.changes ∗ ghostMapAuth γ.tok 1 m ∗ R σ.changes ∗
    ⌜((∀ n, m.lookup n ≠ none → n ≤ σ.rev) ∧ KMStateOk σ) ∧ γ.W σ.changes⌝))

instance kmInvR_persistent (γ : KMNames) (R : List (List Change) → IProp GF) : Persistent (kmInvR γ R) := by
  unfold kmInvR; infer_instance

/-- **The start**, from the KV state's shared half and the right to step it, with the resource at the start's changes
(`kmInv_alloc_half`'s). -/
theorem kmInvR_alloc_half (γk : KVNames) (γs : GName) (σ0 : KVState) (W : List (List Change) → Prop)
    (R : List (List Change) → IProp GF) (hW : W σ0.changes) (h0 : KMStateOk σ0) :
    kvHalfAt γk γs ∗ ghostVar γs (1 : Qp).half σ0 ∗ R σ0.changes ⊢
      |={⊤}=> ∃ γ : KMNames, ⌜γ.kv = γk ∧ γ.W = W⌝ ∗ kmInvR γ R ∗ monoListLbOwn γ.ch σ0.changes := by
  iintro ⟨#Hh, Hσ, HR⟩
  imod (mono_list_own_alloc (GF := GF) σ0.changes) with ⟨%γc, Hc, #Hlb⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit)) with ⟨%γt, Ht⟩
  imod (inv_alloc kmN ⊤ iprop(∃ (σ : KVState) (m : GMap Nat Unit), ghostVar (GF := GF) γs (1 : Qp).half σ ∗
      monoListAuthOwn γc 1 σ.changes ∗ ghostMapAuth γt 1 m ∗ R σ.changes ∗
      ⌜((∀ n, m.lookup n ≠ none → n ≤ σ.rev) ∧ KMStateOk σ) ∧ W σ.changes⌝)) $$ [Hσ Hc Ht HR] with #Hinv
  · inext
    iexists σ0, ∅
    iframe Hσ Hc Ht HR
    ipureintro
    exact ⟨⟨fun n hn => by simp at hn, h0⟩, hW⟩
  imodintro
  iexists ⟨γk, γc, γt, W⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hlb
  unfold kmInvR
  iexists γs
  iframe Hh
  iexact Hinv

/-- `kmInvR_alloc_half` from the KV state's half itself. -/
theorem kmInvR_alloc (γk : KVNames) (σ0 : KVState) (W : List (List Change) → Prop)
    (R : List (List Change) → IProp GF) (hW : W σ0.changes) (h0 : KMStateOk σ0) :
    etcdKV γk σ0 ∗ R σ0.changes ⊢
      |={⊤}=> ∃ γ : KMNames, ⌜γ.kv = γk ∧ γ.W = W⌝ ∗ kmInvR γ R ∗ monoListLbOwn γ.ch σ0.changes := by
  iintro ⟨Hσ, HR⟩
  imod (kvHalfAt_allocH γk σ0 ⊤) $$ Hσ with ⟨%γs, #Hh, Hs⟩
  iapply (kmInvR_alloc_half γk γs σ0 W R hW h0)
  iframe Hh Hs HR

/-! ## Reads -/

/-- **What reading over the adapter needs** (persistent): a read update after any changes seen, and its property of
the state read. -/
def kmReads (γ : KMNames) : IProp GF :=
  iprop(□ ∀ l0 : List (List Change), monoListLbOwn γ.ch l0 -∗
    kvReadAu γ.kv (fun σ => iprop(kmSeenQ γ l0 σ ∗ ⌜γ.W σ.changes⌝)))

instance kmReads_persistent (γ : KMNames) : Persistent (kmReads (GF := GF) γ) := by
  unfold kmReads; infer_instance

/-- A read update that tells more is one that tells less. -/
theorem kvReadAu_mono (γk : KVNames) (Q Q' : KVState → IProp GF) (h : ∀ σ, Q σ ⊢ Q' σ) :
    kvReadAu γk Q ⊢ kvReadAu γk Q' := by
  unfold kvReadAu kvAu
  refine intuitionistically_mono (aupd_comm_mono fun x y => ?_)
  obtain ⟨σ, u⟩ := x
  cases y
  dsimp only [Std.Tele.app, ULift.down]
  exact intuitionistically_mono (h σ)

/-- The read update after changes seen (`km_read_au`'s). -/
theorem kmReads_seen (γ : KMNames) (l0 : List (List Change)) :
    kmReads (GF := GF) γ ∗ monoListLbOwn γ.ch l0 ⊢ kvReadAu γ.kv (kmSeenQ γ l0) := by
  iintro ⟨#H, #Hl⟩
  iunfold kmReads at H
  iapply (kvReadAu_mono γ.kv (fun σ => iprop(kmSeenQ γ l0 σ ∗ ⌜γ.W σ.changes⌝)) _ (fun σ => by
    iintro ⟨H, -⟩; iexact H))
  iapply H $$ Hl

/-- The adapter with a resource can be read. -/
theorem kmReads_of_kmR (γ : KMNames) (R : List (List Change) → IProp GF) [∀ c, Timeless (R c)] :
    kmInvR γ R ⊢ kmReads γ := by
  have Hm := kmN_mask
  iintro #Hinv
  unfold kmReads
  iintro !> %l0 #Hl0
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iunfold kmInvR at Hinv
  icases Hinv with ⟨%γs, #Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %m, Hσ, Hc, Ht, HR, %Hm⟩
  ihave %Hp := mono_list_auth_lb_valid γ.ch 1 σ.changes l0 $$ Hc Hl0
  ihave #Hlb := monoListLbOwn_get γ.ch 1 σ.changes $$ Hc
  imod (kvHalfAt_accH γ.kv γs σ ((((⊤ : CoPset) \ ↑srvRaftN) \ ↑kvN) \ ↑kmN) (kvHalfN_mask_ne "client_kv_model" (by decide))) $$ [$Hh $Hσ] with ⟨Hσ, Hback⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hσ
    imod Hclose $$ [Hσ Hc Ht HR] with -
    · inext; iexists σ, m; iframe Hσ Hc Ht HR; ipureintro; exact Hm
    imodintro
    iempintro
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hσ
    imod Hclose $$ [Hσ Hc Ht HR] with -
    · inext; iexists σ, m; iframe Hσ Hc Ht HR; ipureintro; exact Hm
    imodintro
    imodintro
    unfold kmSeenQ
    iframe Hlb
    ipureintro; exact ⟨Hp.2, Hm.2⟩

/-- The adapter without a resource is the one whose resource is trivial, as far as reading goes. -/
theorem kmReads_of_km (γ : KMNames) : kmInv (GF := GF) γ ⊢ kmReads γ := by
  refine BI.Entails.trans ?_ (kmReads_of_kmR γ (fun _ => iprop(emp)))
  iintro #Hinv
  iunfold kmInv at Hinv
  icases Hinv with ⟨%γs, #Hh, #Hinv⟩
  unfold kmInvR
  iexists γs
  iframe Hh
  iapply inv_iff $$ Hinv
  iintro !> !>
  isplit
  · iintro ⟨%σ, %m, Hσ, Hc, Ht, %Hm⟩
    iexists σ, m
    iframe Hσ Hc Ht
    ipureintro; exact ⟨trivial, Hm⟩
  · iintro ⟨%σ, %m, Hσ, Hc, Ht, -, %Hm⟩
    iexists σ, m
    iframe Hσ Hc Ht
    ipureintro; exact Hm

/-! ## The resource -/

/-- **The resource, opened** at the KV's current changes, which are after any the client saw. -/
theorem kmR_acc (γ : KMNames) (R : List (List Change) → IProp GF) [∀ c, Timeless (R c)]
    (l0 : List (List Change)) :
    kmInvR γ R ∗ monoListLbOwn γ.ch l0 ⊢ |={⊤, ⊤ \ ↑kmN}=> ∃ c, R c ∗ ⌜l0 <+: c ∧ γ.W c⌝ ∗
      (R c ={⊤ \ ↑kmN, ⊤}=∗ True) := by
  iintro ⟨#Hinv, #Hl0⟩
  iunfold kmInvR at Hinv
  icases Hinv with ⟨%γs, -, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %m, Hσ, Hc, Ht, HR, %Hm⟩
  ihave %Hp := mono_list_auth_lb_valid γ.ch 1 σ.changes l0 $$ Hc Hl0
  imodintro
  iexists σ.changes
  iframe HR
  isplitr
  · ipureintro; exact ⟨Hp.2, Hm.2⟩
  iintro HR
  imod Hclose $$ [Hσ Hc Ht HR] with -
  · inext; iexists σ, m; iframe Hσ Hc Ht HR; ipureintro; exact Hm
  imodintro
  itrivial

/-! ## Writes -/

/-- **A write's update with a resource** (fired at most once): the KV's step by `op`, minting the token of the revision
it makes. The writer's `P` steps `R` and yields `X` of the state the write met, which is after `l0`. -/
theorem kmR_write_au (γ : KMNames) (R : List (List Change) → IProp GF) [∀ c, Timeless (R c)]
    (l0 : List (List Change)) (op : KVOp) (P : IProp GF) (X : KVState → IProp GF)
    (hstep : ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → l0 <+: σ.changes → kvRoom σ →
      P ∗ R σ.changes ⊢ |==> (⌜γ.W (kvOpStep op σ).changes⌝ ∗ R (kvOpStep op σ).changes ∗ X σ)) :
    kmInvR γ R ∗ monoListLbOwn γ.ch l0 ∗ P ⊢
      kvOpAu1 γ.kv op (fun σ => iprop(kmWriteQ γ l0 op σ ∗ X σ)) := by
  have Hm := kmN_mask
  iintro ⟨#Hinv, #Hl0, HP⟩
  unfold kvOpAu1 kvAu1
  iauintro
  unfold atomic_acc
  iunfold kmInvR at Hinv
  icases Hinv with ⟨%γs, #Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %m, Hσ, Hc, Ht, HR, %Hm⟩
  ihave %Hp := mono_list_auth_lb_valid γ.ch 1 σ.changes l0 $$ Hc Hl0
  ihave #Hlb := monoListLbOwn_get γ.ch 1 σ.changes $$ Hc
  imod (kvHalfAt_accH γ.kv γs σ ((((⊤ : CoPset) \ ↑srvRaftN) \ ↑kvN) \ ↑kmN) (kvHalfN_mask_ne "client_kv_model" (by decide))) $$ [$Hh $Hσ] with ⟨Hσ, Hback⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hσ
    imod Hclose $$ [Hσ Hc Ht HR] with -
    · inext; iexists σ, m; iframe Hσ Hc Ht HR; ipureintro; exact Hm
    imodintro
    iexact HP
  · iintro ⟨Hσ, %Hroom⟩
    imod Hclose2 with -
    icases Hback with ⟨-, Hback⟩
    imod Hback $$ %op Hσ with Hσ
    imod (hstep σ Hm.1.2 Hm.2 Hp.2 Hroom) $$ [$HP $HR] with ⟨%hW, HR, HX⟩
    obtain ⟨cs, hc1, hc2⟩ := kvOpStep_commit op σ
    obtain ⟨hpre, hrev⟩ := commit_changes σ cs
    rw [← hc1] at hpre
    rw [← hc2] at hrev
    imod (monoListAuthOwn_update (kvOpStep op σ).changes hpre) $$ Hc with ⟨Hc, #Hlb'⟩
    by_cases hr : (kvOpStep op σ).rev = σ.rev + 1
    · have hfresh : m.lookup (σ.rev + 1) = none := by
        cases h : m.lookup (σ.rev + 1) with
        | none => rfl
        | some _ => have := Hm.1.1 _ (by rw [h]; simp); omega
      imod (ghost_map_insert (σ.rev + 1) () hfresh) $$ Ht with ⟨Ht, Htok⟩
      imod Hclose $$ [Hσ Hc Ht HR] with -
      · inext; iexists kvOpStep op σ, _; iframe Hσ Hc Ht HR
        ipureintro
        refine ⟨⟨fun n hn => ?_, Hm.1.2.step op⟩, hW⟩
        by_cases hn1 : n = σ.rev + 1
        · omega
        · have : m.lookup n ≠ none := by
            have h' := GMap.lookup_insert_ne m (v := ()) (Ne.symm hn1)
            exact fun h0 => hn (by rw [← h0]; exact h')
          have := Hm.1.1 n this; omega
      imodintro
      iframe HX
      unfold kmWriteQ
      iframe Hlb' Hlb
      isplitr
      · ipureintro; exact Hp.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      iexact Htok
    · imod Hclose $$ [Hσ Hc Ht HR] with -
      · inext; iexists kvOpStep op σ, m; iframe Hσ Hc Ht HR
        ipureintro
        refine ⟨⟨fun n hn => ?_, Hm.1.2.step op⟩, hW⟩
        have := Hm.1.1 n hn
        rcases hrev with h | h <;> omega
      imodintro
      iframe HX
      unfold kmWriteQ
      iframe Hlb' Hlb
      isplitr
      · ipureintro; exact Hp.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      itrivial

/-- **The right to grant and revoke any lease** (the cluster revokes expired ones on its own), from a resource that
both keep with nothing handed in. -/
theorem kvLeaseRight_of_kmR (γ : KMNames) (R : List (List Change) → IProp GF) [∀ c, Timeless (R c)]
    (hkeep : ∀ op : KVOp, ((∃ id ttl, op = .leaseGrant id ttl) ∨ ∃ id, op = .leaseRevoke id) →
      ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → kvRoom σ →
        R σ.changes ⊢ |==> (⌜γ.W (kvOpStep op σ).changes⌝ ∗ R (kvOpStep op σ).changes)) :
    kmInvR γ R ⊢ kvLeaseRight γ.kv := by
  have key : ∀ op : KVOp, ((∃ id ttl, op = .leaseGrant id ttl) ∨ ∃ id, op = .leaseRevoke id) →
      kmInvR γ R ⊢ kvOpAu γ.kv op (fun _ => iprop(True)) := by
    intro op hop
    iintro #Hinv
    iapply kvOpAu_of_fresh
    iintro !>
    imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch) with #Hlb
    imodintro
    iexists (fun σ => iprop(kmWriteQ γ [] op σ ∗ True))
    iapply (kmR_write_au γ R [] op iprop(emp) (fun _ => iprop(True)) ?_) $$ [$Hinv $Hlb]
    intro σ h1 h2 _ h4
    iintro ⟨-, HR⟩
    imod (hkeep op hop σ h1 h2 h4) $$ HR with ⟨%h, HR⟩
    imodintro
    iframe HR
    ipureintro; exact h
  iintro #Hinv
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    iapply key (.leaseGrant id ttl) (Or.inl ⟨id, ttl, rfl⟩)
    iexact Hinv
  · iintro !> - %id
    iapply kvOpAu_kvRevokeDep _ _ (fun _ => iprop(True))
    iapply key (.leaseRevoke id) (Or.inr ⟨id, rfl⟩)
    iexact Hinv

end Perennial.EtcdGrove.client
