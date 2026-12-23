/- Exact results of two network enqueues followed by FIFO dequeues. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueuePrefixHistory
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueMethodsLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode mvcc txn client

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The store's actual log through revision r has at most n events on this
prefix. There is no constraint on the keys, values, operation types, or order. -/
def queueAtMost (γ : KMNames) (kp : GoString) (r : w64) (n : Nat) : IProp GF :=
  iprop(∃ L : Log, kmLog γ L ∗ ⌜sint.Z r < L.length ∧ prefixWrites L kp (sint.Z r).toNat ≤ n⌝)

instance queueAtMost_persistent (γ : KMNames) (kp : GoString) (r : w64) (n : Nat) :
    Persistent (queueAtMost (GF := GF) γ kp r n) := by
  unfold queueAtMost
  infer_instance

theorem queue_state_at (γ : KMNames) (L : Log) (kp : GoString) (r : w64) (s : List EtcdKv)
    (hb : sint.Z r < L.length) :
    kmLog (GF := GF) γ L ∗ kmEtcdState γ r kp s ⊢
      ⌜s = stateAtPfx L (sint.Z r).toNat kp⌝ := by
  iintro ⟨#HL, Hs⟩
  ihave ⟨%l, #Hl, %hs⟩ := kmEtcdState_elim γ r kp s $$ Hs
  ihave %ht := kmLog_two γ L l $$ [$HL $Hl]
  ipureintro
  obtain ⟨L', h1, h2, -⟩ := ht
  obtain ⟨hpos, hlen, rfl⟩ := hs
  change underPfx kp _ = underPfx kp _
  rw [← stateAt_of_prefix h1 (r := _) (by omega), ← stateAt_of_prefix h2 (r := _) (by omega)]

theorem queue_creation_at (γ : KMNames) (L : Log) (kp k val : GoString) (a : w64)
    (hb : sint.Z a < L.length) :
    kmLog (GF := GF) γ L ∗ keyCreatedAt (EM := etcdModelOfKV γ) kp k val (W64 0) a ⊢
      ⌜0 < sint.Z a ∧ ∃ x, queueCreated L kp (sint.Z a).toNat x ∧
        x.modRev = a ∧ x.value = val⌝ := by
  unfold keyCreatedAt etcdAbsent
  iintro ⟨#HL, ⟨%s, #Hs, %hab⟩, %t, #Ht, %hw⟩
  obtain ⟨ha, -, x, hx, hk, -, hm, -, hv, -⟩ := hw
  have hsub : sint.Z (a - W64 1) = sint.Z a - 1 := by word
  ihave %hs := queue_state_at γ L kp (a - W64 1) s (by omega) $$ [$HL $Hs]
  ihave %ht := queue_state_at γ L kp a t hb $$ [$HL $Ht]
  ipureintro
  rw [show (sint.Z (a - W64 1)).toNat = (sint.Z a).toNat - 1 by omega] at hs
  refine ⟨ha, x, ⟨ht ▸ hx, ?_⟩, hm, hv⟩
  rw [← hs, hk]
  exact hab

/-- The persistent part of a dequeue result. It can be carried to the next
call while the exclusive token stays with the caller. -/
def queueClaimSeen (γ : KMNames) (kp : GoString) (it : EtcdKv) (d : w64) : IProp GF :=
  iprop(revKeyDeleted (EM := etcdModelOfKV γ) kp it.key it.modRev d ∗
    ∃ s, □ kmEtcdState γ (d - W64 1) kp s ∗ ⌜it ∈ s⌝)

instance queueClaimSeen_persistent (γ : KMNames) (kp : GoString) (it : EtcdKv) (d : w64) :
    Persistent (queueClaimSeen (GF := GF) γ kp it d) := by
  unfold queueClaimSeen
  infer_instance

theorem queueClaimSeen_of_dequeue (γ : KMNames) (kp : GoString) (it : EtcdKv) (d : w64) :
    dequeuedAt (GF := GF) (EM := etcdModelOfKV γ) kp kp it d ⊢
      queueClaimSeen γ kp it d ∗ dequeuedAt (EM := etcdModelOfKV γ) kp kp it d := by
  unfold dequeuedAt queueClaimSeen
  iintro ⟨#Hd, Htok, #Hs, %hk⟩
  isplitl []
  · iframe Hd Hs
  iframe Hd Htok Hs
  ipureintro; exact hk

theorem queue_claim_at (γ : KMNames) (L : Log) (kp : GoString) (it : EtcdKv) (d : w64)
    (hb : sint.Z d < L.length) :
    kmLog (GF := GF) γ L ∗ queueClaimSeen γ kp it d ⊢
      ⌜queueClaimed L kp (sint.Z d).toNat it⌝ := by
  unfold queueClaimSeen revKeyDeleted
  iintro ⟨#HL, ⟨%t, %u, -, #Hu, %hd⟩, %s, #Hs, %hi⟩
  have hsub : sint.Z (d - W64 1) = sint.Z d - 1 := by word
  ihave %hs := queue_state_at γ L kp (d - W64 1) s (by omega) $$ [$HL $Hs]
  ihave %hu := queue_state_at γ L kp d u hb $$ [$HL $Hu]
  ipureintro
  rw [show (sint.Z (d - W64 1)).toNat = (sint.Z d).toNat - 1 by omega] at hs
  exact ⟨hs ▸ hi, hu ▸ hd.2.2⟩

theorem queue_pick_at (γ : KMNames) (L : Log) (kp : GoString) (it : EtcdKv) (b d : w64)
    (hb : sint.Z d < L.length) :
    kmLog (GF := GF) γ L ∗ queueSelection (EM := etcdModelOfKV γ) kp b it d ⊢
      ⌜queuePicked L kp (sint.Z b).toNat (sint.Z d).toNat it⌝ := by
  unfold queueSelection
  iintro ⟨#HL, %R, %s, -, #Hs, %hr, Hcase⟩
  ihave %hs := queue_state_at γ L kp R s (by omega) $$ [$HL $Hs]
  subst s
  icases Hcase with (%hget | ⟨%hwait, -⟩)
  · ipureintro; exact ⟨(sint.Z R).toNat, by omega, by omega, Or.inl hget⟩
  ipureintro; exact ⟨(sint.Z R).toNat, by omega, by omega, Or.inr hwait.2⟩

/-- Two successful Enqueues, in program order, ending at revision b. -/
def queueTwo (γ : KMNames) (kp u v : GoString) (b : w64) : IProp GF :=
  iprop(∃ (a : w64) (k k' : GoString), ⌜sint.Z a < sint.Z b⌝ ∗
    keyCreatedAt (EM := etcdModelOfKV γ) kp k u (W64 0) a ∗
    keyCreatedAt (EM := etcdModelOfKV γ) kp k' v (W64 0) b)

instance queueTwo_persistent (γ : KMNames) (kp u v : GoString) (b : w64) :
    Persistent (queueTwo (GF := GF) γ kp u v b) := by
  unfold queueTwo
  infer_instance

/-- Thread the first revision into the next Enqueue. Its weak lower bound
is strict because two successful calls cannot share the same token. -/
theorem queueTwo_of_enqueue (γ : KMNames) (kp u v k k' : GoString) (a b : w64)
    (hab : sint.Z a ≤ sint.Z b) :
    keyCreatedAt (GF := GF) (EM := etcdModelOfKV γ) kp k u (W64 0) a ∗ kmRevTok γ a ∗
      keyCreatedAt (EM := etcdModelOfKV γ) kp k' v (W64 0) b ∗ kmRevTok γ b ⊢
      queueTwo γ kp u v b := by
  iintro ⟨#Hx, Ha, #Hy, Hb⟩
  by_cases h : a = b
  · subst a
    iexfalso
    iapply kmRevTok_excl γ b $$ [$Ha $Hb]
  unfold queueTwo
  iexists a, k, k'
  iframe Hx Hy
  ipureintro; word

theorem queueTwo_at (γ : KMNames) (L : Log) (kp u v : GoString) (b : w64)
    (hb : sint.Z b < L.length) :
    kmLog (GF := GF) γ L ∗ queueTwo γ kp u v b ⊢
      ⌜L[0]? = some [] ∧ ∃ (a : Nat) (x y : EtcdKv), 0 < a ∧ a < (sint.Z b).toNat ∧
        queueCreated L kp a x ∧ queueCreated L kp (sint.Z b).toNat y ∧
        sint.Z x.modRev < sint.Z y.modRev ∧ x.value = u ∧ y.value = v⌝ := by
  unfold queueTwo
  iintro ⟨#HL, %a, %k, %k', %hab, #Hx, #Hy⟩
  ihave %hx := queue_creation_at γ L kp k u a (by omega) $$ [$HL $Hx]
  ihave %hy := queue_creation_at γ L kp k' v b hb $$ [$HL $Hy]
  iunfold kmLog at HL
  icases HL with ⟨%l, -, %hwf⟩
  ipureintro
  obtain ⟨ha, x, hx, hxa, hxu⟩ := hx
  obtain ⟨-, y, hy, hyb, hyv⟩ := hy
  exact ⟨hwf.2.1.1 (by intro h; rw [h, List.length_nil] at hb; omega), (sint.Z a).toNat,
    x, y, by omega, by omega, hx, hy, by rw [hxa, hyb]; exact hab, hxu, hyv⟩

/-- Exact first return, even if the client never makes another call. -/
theorem queue_first_value (γ : KMNames) (kp u v : GoString) (b d : w64) (it : EtcdKv)
    (hbd : sint.Z b < sint.Z d) :
    queueTwo (GF := GF) γ kp u v b ∗ queueClaimSeen γ kp it d ∗
      queueSelection (EM := etcdModelOfKV γ) kp b it d ∗ queueAtMost γ kp d 3 ⊢
      ⌜it.value = u⌝ := by
  unfold queueAtMost
  iintro ⟨#Htwo, #Hd, #Hpick, %L, #HL, %hb⟩
  ihave %ht := queueTwo_at γ L kp u v b (by omega) $$ [$HL $Htwo]
  ihave %hd := queue_claim_at γ L kp it d hb.1 $$ [$HL $Hd]
  ihave %hp := queue_pick_at γ L kp it b d hb.1 $$ [$HL $Hpick]
  ipureintro
  obtain ⟨h0, a, x, y, ha, hab, hx, hy, hlt, hxu, -⟩ := ht
  obtain ⟨heq, -⟩ := queue_first hx hy hd hp h0 ha hab hlt (by omega) hb.2
  exact heq ▸ hxu

/-- Four events through the second claim suffice for both equalities.
No hypothesis about the first return or the event count at the first
claim is needed here. -/
theorem queue_both_values (γ : KMNames) (kp u v : GoString) (b d e : w64) (it it' : EtcdKv)
    (hbd : sint.Z b < sint.Z d) (hde : sint.Z d < sint.Z e) :
    queueTwo (GF := GF) γ kp u v b ∗ queueClaimSeen γ kp it d ∗
      queueSelection (EM := etcdModelOfKV γ) kp b it d ∗
      queueClaimSeen γ kp it' e ∗ queueAtMost γ kp e 4 ⊢
      ⌜it.value = u ∧ it'.value = v⌝ := by
  unfold queueAtMost
  iintro ⟨#Htwo, #Hd, #Hpick, #He, %L, #HL, %hb⟩
  ihave %ht := queueTwo_at γ L kp u v b (by omega) $$ [$HL $Htwo]
  ihave %hd := queue_claim_at γ L kp it d (by omega) $$ [$HL $Hd]
  ihave %hp := queue_pick_at γ L kp it b d (by omega) $$ [$HL $Hpick]
  ihave %he := queue_claim_at γ L kp it' e hb.1 $$ [$HL $He]
  ipureintro
  obtain ⟨h0, a, x, y, ha, hab, hx, hy, hlt, hxu, hyv⟩ := ht
  have hpos : 0 < (sint.Z d).toNat := by
    obtain ⟨R, hR, hRd, -⟩ := hp
    omega
  obtain ⟨hfirst, hsecond⟩ := queue_both hx hy hd hp he (by omega) h0 ha hab hlt (by omega) hb.2
  rw [hfirst, hsecond]
  exact ⟨hxu, hyv⟩

/-- A conditional result on a concrete prefix of the client's log.
Only the event count through d matters, even if L contains later writes. -/
def queueReceipt (γ : KMNames) (kp : GoString) (d : w64) (n : Nat) (P : Prop) : IProp GF :=
  iprop(∃ L : Log, kmLog γ L ∗
    ⌜0 < sint.Z d ∧ sint.Z d < L.length ∧ (prefixWrites L kp (sint.Z d).toNat ≤ n → P)⌝)

instance queueReceipt_persistent (γ : KMNames) (kp : GoString) (d : w64) (n : Nat) (P : Prop) :
    Persistent (queueReceipt (GF := GF) γ kp d n P) := by
  unfold queueReceipt
  infer_instance

/-- The bound can be discharged on any observation covering the claim,
including a later observation made by a different client of this store. -/
theorem queueReceipt_of_count (γ : KMNames) (kp : GoString) (d : w64)
    (n : Nat) (P : Prop) :
    queueReceipt (GF := GF) γ kp d n P ∗ queueAtMost γ kp d n ⊢ ⌜P⌝ := by
  unfold queueReceipt queueAtMost
  iintro ⟨⟨%L, #HL, %hd⟩, %M, #HM, %hm⟩
  ihave %hp := kmLog_two γ L M $$ [$HL $HM]
  ipureintro
  obtain ⟨W, h1, h2, -⟩ := hp
  apply hd.2.2
  rw [← prefixWrites_prefix h1 kp _ (by omega), prefixWrites_prefix h2 kp _ (by omega)]
  exact hm.2

theorem queueReceipt_of_claim (γ : KMNames) (kp : GoString) (it : EtcdKv) (d : w64)
    (n : Nat) (P : Prop) :
    queueClaimSeen (GF := GF) γ kp it d ∗ (queueAtMost γ kp d n -∗ ⌜P⌝) ⊢
      queueReceipt γ kp d n P := by
  unfold queueClaimSeen revKeyDeleted
  iintro ⟨⟨⟨%s, %t, -, #Ht, %hd⟩, -⟩, H⟩
  ihave ⟨%L, #HL, %hb⟩ := kmEtcdState_elim γ d kp t $$ Ht
  unfold queueReceipt
  iexists L
  iframe HL
  by_cases hc : prefixWrites L kp (sint.Z d).toNat ≤ n
  · ihave %hp := H $$ []
    · unfold queueAtMost
      iexists L
      iframe HL
      ipureintro; exact ⟨hb.2.1, hc⟩
    ipureintro; exact ⟨hd.1, hb.2.1, fun _ => hp⟩
  ipureintro; exact ⟨hd.1, hb.2.1, fun h => False.elim (hc h)⟩

open go_etcd_io.etcd.client.v3.experimental.recipes

variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

/-- Start with Queue.wp_EnqueueNetworkZero at the networked queue. The
second call consumes the first call's creation token. -/
theorem Queue.wp_EnqueueSecond [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt]
    (γ : KMNames) (q cl : Loc) (kp u v k : GoString) (a : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ networkQueue (EM := etcdModelOfKV γ) q cl kp ∗
        etcdReached (EM := etcdModelOfKV γ) a ∗
        keyCreatedAt (EM := etcdModelOfKV γ) kp k u (W64 0) a ∗ kmRevTok γ a ∗
        ⌜v.length ≤ recipesStrMax⌝ }}
      (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Enqueue")) (Val #v))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ b : w64, etcdReached (EM := etcdModelOfKV γ) b ∗
          queueTwo γ kp u v b ∗ ⌜0 ≤ sint.Z b⌝) ∨ ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hq, #Hreach, #Hx, Ha, %Hv⟩ HΦ
  iapply Queue.wp_EnqueueNetwork (EM := etcdModelOfKV γ) q cl kp v a $$ [$Hpkg $Hlt $Hq $Hreach]
  · ipureintro; exact Hv
  inext
  iintro %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Hnil, %k', %b, #Hb, #Hy, Htok, %Hle⟩ | %Hne)
  · ileft
    isplitr
    · ipureintro; exact Hnil
    iexists b
    iframe Hb
    ihave #Ht := queueTwo_of_enqueue γ kp u v k k' a b Hle.2 $$ [$Hx $Ha $Hy $Htok]
    iframe Ht
    iunfold keyCreatedAt at Hy
    icases Hy with ⟨-, %s, -, %hw⟩
    ipureintro; omega
  iright; ipureintro; exact Hne

/-- Evidence retained for a second Dequeue, independently of the count
that suffices to validate the first returned value. -/
def queueFirst (γ : KMNames) (kp z : GoString) (b d : w64) : IProp GF :=
  iprop(∃ it : EtcdKv, queueClaimSeen γ kp it d ∗
    queueSelection (EM := etcdModelOfKV γ) kp b it d ∗ ⌜z = it.value ∧ sint.Z b < sint.Z d⌝)

instance queueFirst_persistent (γ : KMNames) (kp z : GoString) (b d : w64) :
    Persistent (queueFirst (GF := GF) γ kp z b d) := by
  unfold queueFirst
  infer_instance

theorem Queue.wp_DequeueFirst [HasExt reflectExt]
    (γ : KMNames) (q cl : Loc) (kp u v : GoString) (b : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ networkQueue (EM := etcdModelOfKV γ) q cl kp ∗
        etcdReached (EM := etcdModelOfKV γ) b ∗ queueTwo γ kp u v b ∗ ⌜0 ≤ sint.Z b⌝ }}
      (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Dequeue")) (Val #()))
    {{ (z : GoString) (err : GoInterface), RET (PairV #z #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ d : w64, etcdReached (EM := etcdModelOfKV γ) d ∗
          queueFirst γ kp z b d ∗ ⌜0 ≤ sint.Z d⌝ ∗
          queueReceipt γ kp d 3 (z = u)) ∨ ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hq, #Hreach, #Htwo, %Hb⟩ HΦ
  iapply Queue.wp_DequeueNetwork (EM := etcdModelOfKV γ) q cl kp b $$ [$Hpkg $Hlt $Hq $Hreach]
  · ipureintro; exact Hb
  inext
  iintro %z %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Hnil, %it, %d, #Hd, Hdq, #Hpick, %Hle⟩ | %Hne)
  · ihave ⟨#Hclaim, -⟩ := queueClaimSeen_of_dequeue γ kp it d $$ Hdq
    ileft
    isplitr
    · ipureintro; exact Hnil
    iexists d
    iframe Hd
    isplitr
    · unfold queueFirst
      iexists it
      iframe Hclaim Hpick
      ipureintro; exact Hle
    isplitr
    · ipureintro; omega
    iapply queueReceipt_of_claim γ kp it d 3 (z = u) $$ [$Hclaim]
    iintro #Hcount
    ihave %heq := queue_first_value γ kp u v b d it Hle.2 $$ [$Htwo $Hclaim $Hpick $Hcount]
    ipureintro; exact Hle.1.trans heq
  iright; ipureintro; exact Hne

/-- Use the revision returned by the first claim as the next lower bound.
The count through this claim certifies both returned strings. -/
theorem Queue.wp_DequeueSecond [HasExt reflectExt]
    (γ : KMNames) (q cl : Loc) (kp u v z : GoString) (b d : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ networkQueue (EM := etcdModelOfKV γ) q cl kp ∗
        etcdReached (EM := etcdModelOfKV γ) d ∗ queueTwo γ kp u v b ∗
        queueFirst γ kp z b d ∗ ⌜0 ≤ sint.Z d⌝ }}
      (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Dequeue")) (Val #()))
    {{ (z' : GoString) (err : GoInterface), RET (PairV #z' #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ e : w64, etcdReached (EM := etcdModelOfKV γ) e ∗
          ⌜sint.Z d < sint.Z e⌝ ∗
          queueReceipt γ kp e 4 (z = u ∧ z' = v)) ∨ ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hq, #Hreach, #Htwo, #Hfirst, %Hd⟩ HΦ
  iunfold queueFirst at Hfirst
  icases Hfirst with ⟨%it, #Hclaim, #Hpick, %Hle⟩
  iapply Queue.wp_DequeueNetwork (EM := etcdModelOfKV γ) q cl kp d $$ [$Hpkg $Hlt $Hq $Hreach]
  · ipureintro; exact Hd
  inext
  iintro %z' %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Hnil, %it', %e, #He, Hdq, -, %Hle'⟩ | %Hne)
  · ihave ⟨#Hclaim', -⟩ := queueClaimSeen_of_dequeue γ kp it' e $$ Hdq
    ileft
    isplitr
    · ipureintro; exact Hnil
    iexists e
    iframe He
    isplitr
    · ipureintro; exact Hle'.2
    iapply queueReceipt_of_claim γ kp it' e 4 (z = u ∧ z' = v) $$ [$Hclaim']
    iintro #Hcount
    ihave %heq := queue_both_values γ kp u v b d e it it' Hle.2 Hle'.2
      $$ [$Htwo $Hclaim $Hpick $Hclaim' $Hcount]
    ipureintro; exact ⟨Hle.1.trans heq.1, Hle'.1.trans heq.2⟩
  iright; ipureintro; exact Hne

end Perennial.EtcdGrove.recipes
end
