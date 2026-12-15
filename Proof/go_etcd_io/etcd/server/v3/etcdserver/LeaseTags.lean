/- Relate each local lease snapshot to a committed physical prefix. A tag
records a prefix and the start of the interval where its lease map is
current. Several tags may refer to the same interval. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImgRow
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDomain

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
noncomputable section
namespace Perennial.EtcdGrove.leaseTags
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts]

abbrev Tag := Nat × List EntryModel

def matchesAt (r : ReadNames) (A : List EntryModel) (M : GMap w64 Loc) : Prop :=
  ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ (M.lookup id).isSome

/-- For each published floor, every snapshot since that floor and before
the current run has the domain of an intermediate committed prefix. -/
def marked (r : ReadNames) (ts : List Tag) (old : List lease.LSnap)
    (A : List EntryModel) : Prop :=
  (old.length,A) ∈ ts ∧ ∀ i P, (i,P) ∈ ts → i ≤ old.length ∧ P <+: A ∧
    ∀ n σ, i ≤ n → old[n]? = some σ →
      ∃ u Q, u ≤ n ∧ (u,Q) ∈ ts ∧ P <+: Q ∧ Q <+: A ∧ matchesAt r Q σ.1

theorem marked_init (r : ReadNames) (A : List EntryModel) :
    marked r [(0,A)] [] A := by
  refine ⟨by simp, ?_⟩
  intro i P h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Nat.le_refl _, List.prefix_rfl, by simp⟩

theorem marked_step (r : ReadNames) (ts : List Tag) (old hs : List lease.LSnap)
    (A B : List EntryModel) (M : GMap w64 Loc) (h : marked r ts old A) (hp : A <+: B)
    (ho : old <+: hs) (hm : matchesAt r A M)
    (hr : ∀ i σ, old.length ≤ i → hs[i]? = some σ → σ.1 = M) :
    marked r (ts ++ [(hs.length,B)]) hs B := by
  refine ⟨by simp, ?_⟩
  intro i P hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨hil,hpa,hok⟩ := h.2 i P hi
    refine ⟨Nat.le_trans hil ho.length_le, hpa.trans hp, ?_⟩
    intro n σ hn hs'
    by_cases hno : n < old.length
    · have hn' : old[n]? = some σ := by
        have he := List.prefix_iff_eq_take.mp ho
        rw [he, List.getElem?_take_of_lt hno]; exact hs'
      obtain ⟨u,Q,hu,hq,hpq,hqa,hqm⟩ := hok n σ hn hn'
      exact ⟨u,Q,hu,List.mem_append_left _ hq,hpq,hqa.trans hp,hqm⟩
    exact ⟨old.length,A,Nat.le_of_not_gt hno,List.mem_append_left _ h.1,hpa,hp,
      by rw [hr n σ (Nat.le_of_not_gt hno) hs']; exact hm⟩
  · rw [List.mem_singleton] at hi
    cases hi
    refine ⟨Nat.le_refl _, List.prefix_rfl, ?_⟩
    intro n σ hn he
    rw [List.getElem?_eq_none hn] at he
    contradiction

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
section receipts
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

def receipt (γl : GName) (n : Nat) (P : List EntryModel) : IProp GF :=
  iprop(∃ (t : GName) (i j : Nat), lease.tagAt γl t ∗ monoListIdxOwn t j (i,P) ∗ ⌜i ≤ n⌝)

instance receipt_persistent (γl : GName) (n : Nat) (P : List EntryModel) :
    Persistent (receipt (GF := GF) γl n P) := by unfold receipt; infer_instance

instance receipt_timeless (γl : GName) (n : Nat) (P : List EntryModel) :
    Timeless (receipt (GF := GF) γl n P) := by unfold receipt; infer_instance

end receipts

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [go_etcd_io.raft.v3.Assumptions]

def tagN : Namespace := nroot .@ "lease_tags"

theorem tagN_sub : (↑tagN : CoPset) ⊆ ⊤ \ ↑lease.lessorRdN :=
  mask_ndot_ne' nroot "lease_tags" "lessor_rd" (by decide)

def body (lr : lease.LessorRdNames) (r : ReadNames) (t v : GName) : IProp GF :=
  iprop(∃ (ts : List Tag) (old : List lease.LSnap) (M : GMap w64 Loc) (A : List EntryModel),
    monoListAuthOwn t 1 ts ∗ monoListLbOwn lr.1 old ∗
    lease.domainHalf lr old.length M ∗ dghostVar v (.own (1 : Qp).half) A ∗
    srvRLogLb r.raft A ∗ ⌜marked r ts old A ∧ matchesAt r A M⌝)

instance body_timeless (lr : lease.LessorRdNames) (r : ReadNames) (t v : GName) :
    Timeless (body (GF := GF) lr r t v) := by
  unfold body lease.domainHalf lease.domainPin; infer_instance

def monitor (γl : GName) (r : ReadNames) : IProp GF :=
  iprop(∃ lr t v, lease.lessorPinR γl lr ∗ lease.tagAt γl t ∗ inv tagN (body lr r t v))

instance monitor_persistent (γl : GName) (r : ReadNames) :
    Persistent (monitor (GF := GF) γl r) := by unfold monitor; infer_instance

def writer (γl : GName) (r : ReadNames) (B : List EntryModel) : IProp GF :=
  iprop(∃ lr t v A, lease.lessorPinR γl lr ∗ lease.tagAt γl t ∗ inv tagN (body lr r t v) ∗
    dghostVar v (.own (1 : Qp).half) A ∗ ⌜A <+: B⌝)

theorem writer_mono (γl : GName) (r : ReadNames) (A B : List EntryModel) (h : A <+: B) :
    writer (GF := GF) γl r A ⊢ writer γl r B := by
  unfold writer
  iintro ⟨%lr, %t, %v, %P, #Hp, #Hk, #Hi, Hv, %hp⟩
  iexists lr, t, v, P; iframe Hp Hk Hi Hv; ipureintro; exact hp.trans h

variable [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- Publish a changed domain in the same invariant opening in which the
lessor appends the new snapshot. The former run now belongs to the past. -/
theorem write (γl : GName) (r : ReadNames) (A : List EntryModel) (L : List w64)
    (he : ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ id ∈ L) :
    writer (GF := GF) γl r A ∗ srvRLogLb r.raft A ⊢
      lease.domainStep γl L ⊤ (writer γl r A) := by
  unfold writer lease.domainStep lease.domainRead
  iintro ⟨⟨%lr, %t, %v, %P, #Hp, #Hk, #Hi, Hv, %hp⟩, #HA⟩ %lr' %hs %σ %hl #Hp' #Hhs
    ⟨%b, %M, Hd, %hr⟩
  ihave %hle := lease.lessorPinR_agree γl lr lr' $$ [$Hp $Hp']
  subst lr'
  have hN := tagN_sub
  iinv Hi with >Hb Hcl
  iunfold body at Hb
  icases Hb with ⟨%ts, %old, %M', %P', Ht, #Ho, Hd', Hv', #HP, %hok⟩
  ihave %heq := dghostVar_agree _ _ _ _ _ $$ Hv Hv'
  subst P'
  ihave %hd := lease.domainHalf_agree lr _ _ _ _ $$ [Hd Hd']
  · iframe Hd Hd'
  cases hd
  ihave %ho := mono_list_lb_valid lr.1 old hs $$ Ho Hhs
  have hop : old <+: hs := ho.resolve_right (fun h => Nat.not_le_of_lt hr.1 h.length_le)
  have hmark := marked_step r ts old hs P A M hok.1 hp hop hok.2 hr.2
  imod lease.domainHalf_update lr _ hs.length _ σ.1 $$ [$Hd $Hd'] with ⟨Hd,Hd'⟩
  imod dghostVar_update_halves A v _ _ $$ Hv Hv' with ⟨Hv,Hv'⟩
  imod monoListAuthOwn_update_app [(hs.length,A)] $$ Ht with ⟨Ht,-⟩
  imod Hcl $$ [Ht Hd' Hv'] with -
  · inext; iunfold body; iexists (ts ++ [(hs.length,A)]), hs, σ.1, A
    iframe Ht Hhs Hd' Hv' HA
    ipureintro; exact ⟨hmark, fun id => (he id).trans (hl id)⟩
  imodintro
  isplitl [Hd]
  · iexists hs.length, σ.1; iframe Hd; ipureintro; exact lease.domainRun_snoc hs σ
  iexists lr, t, v, A; iframe Hp Hk Hi Hv; ipureintro; exact List.prefix_rfl

/-- Record an entry that was published to a client. If ordinary entries
intervened, the domain is unchanged but the published prefix advances. -/
theorem publish (γl : GName) (r : ReadNames) (A : List EntryModel) (n : Nat)
    (σ : lease.LSnap) (hm : matchesAt r A σ.1) (lr : lease.LessorRdNames)
    (hs : List lease.LSnap) (hn : n + 1 = hs.length) (hσ : hs[n]? = some σ) :
    writer (GF := GF) γl r A ∗ srvRLogLb r.raft A ∗ lease.lessorRdInv γl ∗
      lease.lessorPinR γl lr ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ⊢
      |={⊤}=> writer γl r A ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ∗ receipt γl n A := by
  unfold writer lease.lessorRdInv
  iintro ⟨⟨%lr', %t, %v, %P, #Hp', #Hk, #Hi, Hv, %hp⟩, #HA, ⟨%lr'', #Hp'', #Hrd, -⟩, #Hp, Hh⟩
  ihave %he := lease.lessorPinR_agree γl lr lr' $$ [$Hp $Hp']
  subst lr'
  ihave %he := lease.lessorPinR_agree γl lr lr'' $$ [$Hp $Hp'']
  subst lr''
  iinv Hrd with Hb Hclose
  iunfold lease.lessorRdBody at Hb
  icases Hb with ⟨%hs', %Sm, >Hh', Hs, Hok, Hmono, HU, Htie, Hids, HW, >Hd, HQ⟩
  ihave %he := monoListAuthOwn_agree lr.1 _ _ hs hs' $$ Hh Hh'
  obtain ⟨-,rfl⟩ := he
  iunfold lease.domainRead at Hd
  icases Hd with ⟨%b, %M, Hd, %hr⟩
  have hN := tagN_sub
  iinv Hi with >Hb Hcl
  iunfold body at Hb
  icases Hb with ⟨%ts, %old, %M', %P', Ht, #Ho, Hd', Hv', #HP, %hok⟩
  ihave %heq := dghostVar_agree _ _ _ _ _ $$ Hv Hv'
  subst P'
  ihave %hd := lease.domainHalf_agree lr _ _ _ _ $$ [Hd Hd']
  · iframe Hd Hd'
  cases hd
  have hle : old.length ≤ n := by have := hr.1; omega
  rw [hr.2 n σ hle hσ] at hm
  have hmark := marked_step r ts old old P A M hok.1 hp List.prefix_rfl hok.2
    (by intro i τ h h'; rw [List.getElem?_eq_none h] at h'; contradiction)
  imod dghostVar_update_halves A v _ _ $$ Hv Hv' with ⟨Hv,Hv'⟩
  imod monoListAuthOwn_update_app [(old.length,A)] $$ Ht with ⟨Ht,#Hlb⟩
  ihave #Hidx := monoListIdxOwn_get ts.length (old.length,A) (by simp) $$ Hlb
  imod Hcl $$ [Ht Hd' Hv'] with -
  · inext; iunfold body; iexists (ts ++ [(old.length,A)]), old, M, A
    iframe Ht Ho Hd' Hv' HA
    ipureintro; exact ⟨hmark,hm⟩
  imod Hclose $$ [Hh' Hs Hok Hmono HU Htie Hids HW Hd HQ] with -
  · inext; iunfold lease.lessorRdBody; iexists hs, Sm; iframe Hh' Hs Hok Hmono HU Htie Hids HW HQ
    iunfold lease.domainRead; iexists old.length, M; iframe Hd; ipureintro; exact hr
  imodintro; iframe Hh
  isplitl [Hv]
  · iexists lr,t,v,A; iframe Hp Hk Hi Hv; ipureintro; exact List.prefix_rfl
  iunfold receipt; iexists t, old.length, ts.length; iframe Hk Hidx; ipureintro; exact hle

theorem alloc (γl : GName) (r : ReadNames) (A : List EntryModel) (n : Nat)
    (σ : lease.LSnap) (hm : matchesAt r A σ.1) (lr : lease.LessorRdNames)
    (hs : List lease.LSnap) (hn : n + 1 = hs.length) (hσ : hs[n]? = some σ) :
    lease.domainOwn (GF := GF) γl ∗ srvRLogLb r.raft A ∗ lease.lessorRdInv γl ∗
      lease.lessorPinR γl lr ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ⊢
      |={⊤}=> writer γl r A ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ∗ monitor γl r := by
  unfold lease.domainOwn lease.lessorRdInv lease.tagRaw
  iintro ⟨⟨%lr', %b, %M, #Hp', Hd, %k, #Hk, Hreg⟩, #HA, ⟨%lr'', #Hp'', #Hrd, -⟩, #Hp, Hh⟩
  ihave %he := lease.lessorPinR_agree γl lr lr' $$ [$Hp $Hp']
  subst lr'
  ihave %he := lease.lessorPinR_agree γl lr lr'' $$ [$Hp $Hp'']
  subst lr''
  iinv Hrd with Hb Hclose
  iunfold lease.lessorRdBody at Hb
  icases Hb with ⟨%hs', %Sm, >Hh', Hs, Hok, Hmono, HU, Htie, Hids, HW, >Hd', HQ⟩
  ihave %he := monoListAuthOwn_agree lr.1 _ _ hs hs' $$ Hh Hh'
  obtain ⟨-,rfl⟩ := he
  iunfold lease.domainRead at Hd'
  icases Hd' with ⟨%b', %M', Hd', %hr⟩
  ihave %hd := lease.domainHalf_agree lr _ _ _ _ $$ [Hd Hd']
  · iframe Hd Hd'
  cases hd
  have hle : b ≤ n := by have := hr.1; omega
  rw [hr.2 n σ hle hσ] at hm
  imod Hclose $$ [Hh' Hs Hok Hmono HU Htie Hids HW Hd' HQ] with -
  · inext; iunfold lease.lessorRdBody; iexists hs, Sm; iframe Hh' Hs Hok Hmono HU Htie Hids HW HQ
    iunfold lease.domainRead; iexists b, M; iframe Hd'; ipureintro; exact hr
  let old := hs.take b
  have ho : old.length = b := by simp [old,Nat.min_eq_left (Nat.le_of_lt hr.1)]
  ihave #Hlb := monoListLbOwn_get lr.1 (1 : Qp).half hs $$ Hh
  ihave #Ho := monoListLbOwn_le old (List.take_prefix b hs) $$ Hlb
  imod mono_list_own_alloc (GF := GF) [(b,A)] with ⟨%t, Ht, -⟩
  imod dghostVar_update (some t) k none $$ Hreg with Hreg
  imod dghostVar_persist k 1 (some t) $$ Hreg with #Hreg
  ihave #Htag : lease.tagAt (GF := GF) γl t $$ []
  · iunfold lease.tagAt; iexists lr,k; iframe Hp Hk Hreg
  imod dghostVar_alloc (GF := GF) A with ⟨%v,Hv⟩
  icases dghostVar_split v A (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hv] with ⟨Hv,Hv'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hv
  imod inv_alloc tagN ⊤ (body lr r t v) $$ [Ht Hd Hv'] with #Hi
  · inext; iunfold body; iexists [(b,A)], old, M, A
    rw [ho]
    iframe Ht Hd Hv' HA Ho
    ipureintro; refine ⟨⟨by simp [ho], ?_⟩,hm⟩
    intro i P hi
    simp only [List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl,rfl⟩ := hi
    refine ⟨by omega, List.prefix_rfl, ?_⟩
    intro j τ hj ht
    rw [List.getElem?_eq_none (by omega)] at ht
    contradiction
  imodintro; iframe Hh
  isplitl [Hv]
  · iunfold writer; iexists lr,t,v,A; iframe Hp Htag Hi Hv; ipureintro; exact List.prefix_rfl
  iunfold monitor; iexists lr,t,v; iframe Hp Htag Hi

/-- A later snapshot is either in the current run or in an earlier,
already closed run. In both cases return a tag for the next listing. -/
theorem read (γl : GName) (r : ReadNames) (P : List EntryModel) (j n : Nat)
    (ids : List w64) (hj : j ≤ n) :
    monitor (GF := GF) γl r ∗ lease.lessorRdInv γl ∗ receipt γl j P ∗
      lease.leaseIdsAt γl n ids ⊢ |={⊤}=> ∃ Q, srvRLogLb r.raft Q ∗ receipt γl n Q ∗
        ⌜P <+: Q ∧ ∀ id, id ∈ ids ↔ id ∈ (kvLeases r.kv (r.raft.pre ++ Q)).ids⌝ := by
  unfold monitor lease.lessorRdInv receipt lease.leaseIdsAt lease.lessorAt
  iintro ⟨⟨%lr, %t, %v, #Hp, #Hk, #Hi⟩, ⟨%lr', #Hp', #Hrd, -⟩, ⟨%t', %b, %a, #Hk', #Hidx, %hb⟩,
    %σ, %hids, %lr'', #Hp'', #Hσ⟩
  ihave %he := lease.lessorPinR_agree γl lr lr' $$ [$Hp $Hp']
  subst lr'
  ihave %he := lease.lessorPinR_agree γl lr lr'' $$ [$Hp $Hp'']
  subst lr''
  ihave %he := lease.tagAt_agree γl t t' $$ [$Hk $Hk']
  subst t'
  iinv Hrd with Hb Hclose
  iunfold lease.lessorRdBody at Hb
  icases Hb with ⟨%hs, %Sm, >Hh, Hs, Hok, Hmono, HU, Htie, Hids, HW, >Hd, HQ⟩
  ihave %hσ := mono_list_auth_idx_lookup lr.1 _ hs n σ $$ Hh Hσ
  iunfold lease.domainRead at Hd
  icases Hd with ⟨%c, %M, Hd, %hr⟩
  have hN := tagN_sub
  iinv Hi with >Hb Hcl
  iunfold body at Hb
  icases Hb with ⟨%ts, %old, %M', %A, Ht, #Ho, Hd', Hv, #HA, %hok⟩
  ihave %hd := lease.domainHalf_agree lr _ _ _ _ $$ [Hd Hd']
  · iframe Hd Hd'
  cases hd
  ihave %ho := mono_list_auth_lb_valid lr.1 _ hs old $$ Hh Ho
  ihave %ht := mono_list_auth_idx_lookup t 1 ts a (b,P) $$ Ht Hidx
  ihave #Hlb := monoListLbOwn_get t 1 ts $$ Ht
  imod Hcl $$ [Ht Hd' Hv] with -
  · inext; iunfold body; iexists ts, old, M, A
    iframe Ht Ho Hd' Hv HA
    ipureintro; exact hok
  imod Hclose $$ [Hh Hs Hok Hmono HU Htie Hids HW Hd HQ] with -
  · inext; iunfold lease.lessorRdBody; iexists hs, Sm; iframe Hh Hs Hok Hmono HU Htie Hids HW HQ
    iunfold lease.domainRead; iexists old.length, M; iframe Hd; ipureintro; exact hr
  obtain ⟨-,hpa,hprev⟩ := hok.1.2 b P (List.mem_of_getElem? ht)
  have hx : ∃ u Q, u ≤ n ∧ (u,Q) ∈ ts ∧ P <+: Q ∧ Q <+: A ∧ matchesAt r Q σ.1 := by
    by_cases h : old.length ≤ n
    · exact ⟨old.length,A,h,hok.1.1,hpa,List.prefix_rfl,by rw [hr.2 n σ h hσ]; exact hok.2⟩
    apply hprev n σ (Nat.le_trans hb hj)
    rw [List.prefix_iff_eq_take.mp ho.2, List.getElem?_take_of_lt (Nat.not_le.mp h)]
    exact hσ
  obtain ⟨u,Q,hu,hmem,hpq,hqa,hqm⟩ := hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
  ihave #Ht := monoListIdxOwn_get i (u,Q) hi $$ Hlb
  ihave #HQ := srvRLogLb_mono r.raft Q A hqa $$ HA
  imodintro; iexists Q; iframe HQ
  isplitr
  · iexists t,u,i; iframe Hk Ht; ipureintro; exact hu
  ipureintro; exact ⟨hpq, fun id => (hids.2 id).trans (hqm id).symm⟩

end Perennial.EtcdGrove.leaseTags
