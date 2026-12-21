/-
Testing two creation revisions together after two successful acquisitions.
A wait can outlive its own key. All success cases, including `keyRecreated`
and `campaignLost`, give a lower bound on creation revisions under the
prefix. A later linearizable read cannot find both guards true for
distinct creation revisions. No timing or lease-liveness premise is needed.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvElection
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvAcquisition
public import Proof.fmt.WalName

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- A positive creation-revision comparison cannot succeed on a missing key. -/
theorem createGuard_true (key : GoString) (rev : w64) (s : List EtcdKv)
    (hpos : 0 < sint.Z rev) (h : cmpHolds s (createGuard key rev) = true) :
    HasKeyAt key rev s := by
  simp only [cmpHolds, createGuard, compareM, cmpKeyM] at h
  by_cases hempty : s.filter (fun v => inRange key [] v.key) = []
  · simp [hempty, cmpKv, zeroKv, int64Cmp, cmpSign, CmpOp.holds, hpos] at h
  · simp only [hempty, ite_false] at h
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hempty
    have hv' := List.all_eq_true.mp h v hv
    obtain ⟨hvs, hk⟩ := List.mem_filter.mp hv
    refine ⟨v, hvs, by simpa [inRange] using hk, ?_⟩
    by_cases hlt : sint.Z v.createRev < sint.Z rev <;>
      simp [cmpKv, int64Cmp, cmpSign, CmpOp.holds, hlt] at hv'
    exact hv'

/-- Check both acquisition guards in one transaction. The default Get forces
a linearizable read. Without it, a stale member could still see both keys queued. -/
def fenceTxn (k₁ k₂ : GoString) (c₁ c₂ : w64) : TxnModel :=
  { cmps := [createGuard k₁ c₁, createGuard k₂ c₂],
    thenOps := [.get (keyOp k₂)], elseOps := [] }

theorem fenceTxn_under (pfx k₁ k₂ : GoString) (c₁ c₂ : w64)
    (h₁ : pfx <+: k₁) (h₂ : pfx <+: k₂) :
    (fenceTxn k₁ k₂ c₁ c₂).Under pfx := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [fenceTxn, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact keyRangeUnder_key pfx k₁ h₁
    · exact keyRangeUnder_key pfx k₂ h₂
  · intro op hop
    simp only [fenceTxn, List.mem_singleton] at hop
    subst hop
    obtain ⟨hk, he, -⟩ := keyOp_fields k₂
    show KeyRangeUnder pfx (keyOp k₂).key (keyOp k₂).base.rangeEnd
    rw [hk, he]
    exact keyRangeUnder_key pfx k₂ h₂
  · simp [fenceTxn]

theorem fenceTxn_size (k₁ k₂ : GoString) (c₁ c₂ : w64)
    (h₁ : k₁.length ≤ 2 ^ 28) (h₂ : k₂.length ≤ 2 ^ 28) :
    txnSizeOk (fenceTxn k₁ k₂ c₁ c₂) := by
  have hq := keyOp_shape h₂
  unfold OpShape at hq
  unfold txnSizeOk txnWireLen fenceTxn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TxnOp.wireLen, opWireLen,
    cmpWireLen, createGuard, compareM, cmpKeyM, wireSlack, List.length_nil]
  omega

theorem fenceTxn_linearizable (k₁ k₂ : GoString) (c₁ c₂ : w64) :
    (fenceTxn k₁ k₂ c₁ c₂).linearizable = true := by
  simp [TxnModel.linearizable, fenceTxn, TxnOp.linearizable, (keyOp_t k₂).2.2.2.2]

theorem fenceTxn_read (k₁ k₂ : GoString) (c₁ c₂ r : w64) (s : List EtcdKv) :
    txnWrote (runTxn r s (fenceTxn k₁ k₂ c₁ c₂)).2.2 = false := by
  unfold runTxn TxnModel.branch
  dsimp only
  split <;> simp [fenceTxn, runOps, applyTxnOp, txnWrote, TxnOpResult.wrote]

/-- Decoding the unpadded hexadecimal lease magnitude recovers the input. -/
private theorem hexNat_roundtrip (n : Nat) :
    fmt.hexValue (_root_.Perennial.fmt.hexNat n) = n ∧
      ∀ b ∈ _root_.Perennial.fmt.hexNat n, fmt.isHexByte b = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 16 with h | h
    · rw [_root_.Perennial.fmt.hexNat_of_lt h]
      obtain ⟨h₁, h₂⟩ := fmt.hexDigitByte_hex h
      simp [fmt.hexValue, h₁, h₂]
    · rw [_root_.Perennial.fmt.hexNat_of_ge h]
      obtain ⟨hval, hbytes⟩ := ih (n / 16) (by omega)
      obtain ⟨h₁, h₂⟩ := fmt.hexDigitByte_hex (Nat.mod_lt n (by decide : 0 < 16))
      constructor
      · unfold fmt.hexValue at *
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hval, h₂]
        omega
      · intro b hb
        rcases List.mem_append.mp hb with h | h
        · exact hbytes b h
        · rw [List.mem_singleton.mp h]; exact h₁

/-- The minus sign is not a hexadecimal digit. -/
private theorem hexNat_not_negative (n : Nat) (bs : GoString) :
    _root_.Perennial.fmt.hexNat n ≠ W8 45 :: bs := by
  intro he
  have h := (hexNat_roundtrip n).2 (W8 45) (by rw [he]; simp)
  exact absurd h (by decide)

/-- Two different session lease IDs yield different keys under the same
prefix, including when formatting a negative signed ID. -/
theorem sessionKey_injective (pfx : GoString) (i j : w64)
    (he : sessionKey pfx i = sessionKey pfx j) : i = j := by
  unfold sessionKey at he
  have hh := List.append_cancel_left he
  simp only [_root_.Perennial.fmt.hexPad, _root_.Perennial.fmt.padZeros, Nat.zero_sub,
    List.replicate_zero, List.nil_append] at hh
  have hm : ∀ n m, _root_.Perennial.fmt.hexNat n = _root_.Perennial.fmt.hexNat m → n = m := by
    intro n m h
    exact (hexNat_roundtrip n).1.symm.trans ((congrArg fmt.hexValue h).trans (hexNat_roundtrip m).1)
  have hz : sint.Z i = sint.Z j := by
    split at hh <;> split at hh
    · have := hm _ _ (List.cons.inj hh).2
      omega
    · exact absurd hh.symm (hexNat_not_negative _ _)
    · exact absurd hh (hexNat_not_negative _ _)
    · have := hm _ _ hh
      omega
  word

section history
variable {GF : BundledGFunctors} [EM : EtcdModel GF]

/-- After a successful wait at R, nothing older than c remains. This fact
does not require the waiting key itself to be present. -/
def fenceAt (pfx : GoString) (c R : w64) : IProp GF :=
  iprop(∃ s : List EtcdKv, □ etcdState R pfx s ∗
    ⌜0 < sint.Z c ∧ sint.Z c ≤ sint.Z R ∧ ∀ v ∈ s, sint.Z c ≤ sint.Z v.createRev⌝)

instance fenceAt_persistent (pfx : GoString) (c R : w64) :
    Persistent (fenceAt (GF := GF) pfx c R) := by
  unfold fenceAt; infer_instance

/-- Both success cases of Mutex.Lock give the same fence. -/
theorem lock_fence (pfx key : GoString) (c R : w64)
    (hc : 0 < sint.Z c) (hr : sint.Z c ≤ sint.Z R) :
    (lockedAt (GF := GF) pfx key c R ∨ keyRecreated pfx key c R) ⊢ fenceAt pfx c R := by
  unfold lockedAt keyRecreated fenceAt
  iintro (⟨%s, #Hs, %H⟩ | ⟨%s, #Hs, %H⟩) <;>
    iexists s <;> iframe Hs <;> ipureintro <;> exact ⟨hc, hr, H.2⟩

/-- Both success cases of Election.Campaign give the same fence. -/
theorem campaign_fence (pfx key : GoString) (c R : w64)
    (hc : 0 < sint.Z c) (hr : sint.Z c ≤ sint.Z R) :
    (leaderAt (GF := GF) pfx key c R ∨ campaignLost pfx key c R) ⊢ fenceAt pfx c R := by
  unfold leaderAt lockedAt campaignLost fenceAt
  iintro (⟨%s, #Hs, %H⟩ | ⟨%s, #Hs, %H⟩) <;>
    iexists s <;> iframe Hs <;> ipureintro <;> exact ⟨hc, hr, H.2⟩

/-- Any creation revision present at a later read is at least the fence.
An older one would have persisted through the wait. -/
theorem fenceAt_lower_bound (pfx : GoString) (c R r : w64) (s : List EtcdKv)
    (hr : sint.Z R ≤ sint.Z r) :
    fenceAt (GF := GF) pfx c R ∗ etcdState r pfx s ⊢
      ⌜0 < sint.Z c ∧ ∀ v ∈ s, sint.Z c ≤ sint.Z v.createRev⌝ := by
  unfold fenceAt
  iintro ⟨⟨%s₀, #Hs₀, %H⟩, Hs⟩
  ihave %Hp := etcdState_create_persist r R pfx s s₀ $$ [$Hs $Hs₀]
  ipureintro
  obtain ⟨hpos, hc, hmin⟩ := H
  refine ⟨hpos, fun v hv => ?_⟩
  refine Int.not_lt.1 fun h => ?_
  obtain ⟨v', hv', -, he⟩ := Hp v hv (by omega) hr
  have := hmin v' hv'
  rw [he] at this
  omega

/-- If the guards from two acquisitions both succeed at a later revision,
their creation revisions must be equal. The keys need not be distinct. -/
theorem fenceTxn_agree (pfx k₁ k₂ : GoString) (c₁ c₂ R₁ R₂ r : w64) (s : List EtcdKv)
    (h₁ : sint.Z R₁ ≤ sint.Z r) (h₂ : sint.Z R₂ ≤ sint.Z r) :
    fenceAt (GF := GF) pfx c₁ R₁ ∗ fenceAt pfx c₂ R₂ ∗ □ etcdState r pfx s ⊢
      ⌜(runTxn r s (fenceTxn k₁ k₂ c₁ c₂)).1 = true → c₁ = c₂⌝ := by
  iintro ⟨#H₁, #H₂, #Hs⟩
  ihave %Hmin₁ := fenceAt_lower_bound pfx c₁ R₁ r s h₁ $$ [$H₁ $Hs]
  ihave %Hmin₂ := fenceAt_lower_bound pfx c₂ R₂ r s h₂ $$ [$H₂ $Hs]
  ipureintro
  intro h
  simp only [runTxn, fenceTxn, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨v₁, hv₁, -, hc₁⟩ := createGuard_true k₁ c₁ s Hmin₁.1 h.1
  obtain ⟨v₂, hv₂, -, hc₂⟩ := createGuard_true k₂ c₂ s Hmin₂.1 h.2
  have hl := Hmin₁.2 v₂ hv₂
  have hr := Hmin₂.2 v₁ hv₁
  rw [hc₂] at hl
  rw [hc₁] at hr
  word

/-- Choose the commit's lower bound using only the two reached revisions
returned by the acquisition calls. -/
theorem fenceTxn_reached (R₁ R₂ : w64) :
    etcdReached (GF := GF) R₁ ∗ etcdReached R₂ ⊢
      ∃ lo : w64, etcdReached lo ∗ ⌜sint.Z R₁ ≤ sint.Z lo ∧ sint.Z R₂ ≤ sint.Z lo⌝ := by
  iintro ⟨#H₁, #H₂⟩
  rcases Int.le_total (sint.Z R₁) (sint.Z R₂) with h | h
  · iexists R₂; iframe H₂; ipureintro; exact ⟨h, Int.le_refl _⟩
  · iexists R₁; iframe H₁; ipureintro; exact ⟨Int.le_refl _, h⟩

end history

section client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

omit [GooseSemantics] in
/-- Two acquisitions by different sessions have different creation
revisions if at least one initial transaction created its key. -/
theorem acquisition_distinct (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ : w64)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (hid : id₁ ≠ id₂) (hf : b₁ = true ∨ b₂ = true) :
    acquisition (GF := GF) pfx k₁ id₁ c₁ t₁ b₁ ∗ acquisition pfx k₂ id₂ c₂ t₂ b₂ ⊢
      ⌜c₁ ≠ c₂⌝ := by
  unfold acquisition
  iintro ⟨⟨%hk₁, -, H₁⟩, ⟨%hk₂, -, H₂⟩⟩
  by_cases he : c₁ = c₂
  · subst c₂
    have hne : k₁ ≠ k₂ := fun h =>
      hid (sessionKey_injective pfx id₁ id₂ (hk₁.symm.trans (h.trans hk₂)))
    rcases hf with rfl | rfl
    · ihave %H := acquisitionState_same_key pfx k₁ k₂ c₁ b₂ $$ [$H₁ $H₂]
      exact absurd H hne
    · ihave %H := acquisitionState_same_key pfx k₂ k₁ c₁ b₁ $$ [$H₂ $H₁]
      exact absurd H.symm hne
  ipureintro; exact he

/-- Commit at a lower bound covering both waits. For two distinct creation
revisions, either the RPC failed or its Succeeded field is false. The result
does not assume either session is still alive. -/
theorem fenceTxn_exclusion (pfx k₁ k₂ : GoString) (c₁ c₂ R₁ R₂ lo : w64)
    (resp : Loc) (err : GoInterface) (hne : c₁ ≠ c₂)
    (h₁ : sint.Z R₁ ≤ sint.Z lo) (h₂ : sint.Z R₂ ≤ sint.Z lo) :
    fenceAt (GF := GF) pfx c₁ R₁ ∗ fenceAt pfx c₂ R₂ ∗
      txnCommitResult pfx lo (fenceTxn k₁ k₂ c₁ c₂) resp err ⊢
      ⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false) := by
  unfold txnCommitResult
  iintro ⟨#H₁, #H₂, (%Herr | ⟨%Herr, %r, %s, #Hr, -, %Hlo, #Hts⟩)⟩
  · ileft; ipureintro; exact Herr
  have hle := Hlo.1 (fenceTxn_linearizable k₁ k₂ c₁ c₂)
  iright
  isplitr
  · ipureintro; exact Herr
  rw [fenceTxn_read]
  ihave #Hs := txnStates_read _ _ _ _ $$ Hts
  ihave %Hagree := fenceTxn_agree pfx k₁ k₂ c₁ c₂ R₁ R₂ r s
    (Int.le_trans h₁ hle) (Int.le_trans h₂ hle) $$ [$H₁ $H₂ $Hs]
  have hok := Bool.eq_false_iff.2 (fun h => hne (Hagree h))
  iunfold txnRespAt at Hr
  icases Hr with ⟨%hdr, %sl, %ps, -, -, -, #Hok, -⟩
  rw [← hok]
  iexact Hok

/-- For two fresh acquisitions the creation commits' exclusive tokens
discharge distinctness. This does not apply to reusing a session's key. -/
theorem fenceTxn_exclusion_of_tokens (pfx k₁ k₂ : GoString) (c₁ c₂ R₁ R₂ lo : w64)
    (resp : Loc) (err : GoInterface)
    (h₁ : sint.Z R₁ ≤ sint.Z lo) (h₂ : sint.Z R₂ ≤ sint.Z lo) :
    (fenceAt (GF := GF) pfx c₁ R₁ ∗ etcdRevToken c₁) ∗
      (fenceAt pfx c₂ R₂ ∗ etcdRevToken c₂) ∗
      txnCommitResult pfx lo (fenceTxn k₁ k₂ c₁ c₂) resp err ⊢
      ⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false) := by
  iintro ⟨⟨#H₁, T₁⟩, ⟨#H₂, T₂⟩, Hres⟩
  by_cases h : c₁ = c₂
  · subst c₂
    iexfalso
    iapply etcdRevToken_excl c₁
    iframe
  iapply fenceTxn_exclusion pfx k₁ k₂ c₁ c₂ R₁ R₂ lo resp err h h₁ h₂
  iframe H₁ H₂ Hres

/-- On distinct leases, the only possible double success requires both
acquisitions to have reused existing keys. A caller controlling all writes
under this prefix can rule this out by proving at least one fresh create. -/
theorem fenceTxn_conflict_requires_reuse (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ R₁ R₂ lo : w64)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (resp : Loc) (err : GoInterface) (hid : id₁ ≠ id₂)
    (h₁ : sint.Z R₁ ≤ sint.Z lo) (h₂ : sint.Z R₂ ≤ sint.Z lo) :
    (fenceAt (GF := GF) pfx c₁ R₁ ∗ acquisition pfx k₁ id₁ c₁ t₁ b₁) ∗
      (fenceAt pfx c₂ R₂ ∗ acquisition pfx k₂ id₂ c₂ t₂ b₂) ∗
      txnCommitResult pfx lo (fenceTxn k₁ k₂ c₁ c₂) resp err ⊢
      ⌜b₁ = false ∧ b₂ = false ∧ c₁ = c₂⌝ ∨ ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false) := by
  iintro ⟨⟨#H₁, A₁⟩, ⟨#H₂, A₂⟩, Hres⟩
  by_cases he : c₁ = c₂
  · ileft
    by_cases hf : b₁ = true ∨ b₂ = true
    · ihave %H := acquisition_distinct pfx k₁ k₂ id₁ id₂ c₁ c₂ t₁ t₂ b₁ b₂ hid hf $$ [$A₁ $A₂]
      exact absurd he H
    ipureintro
    exact ⟨Bool.eq_false_iff.2 (fun h => hf (.inl h)), Bool.eq_false_iff.2 (fun h => hf (.inr h)), he⟩
  iright
  iapply fenceTxn_exclusion pfx k₁ k₂ c₁ c₂ R₁ R₂ lo resp err he h₁ h₂
  iframe H₁ H₂ Hres

end client

end concurrency
end EtcdGrove
end Perennial
