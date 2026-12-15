/- Preserve the highest published lease observation at a member across
crashes. On readiness the new lessor must have caught up to that prefix. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTags
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseStableView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthMemberFloor

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.lease.Assumptions]

def floorN : Namespace := nroot .@ "member_lease_floor"

/-- The revocable view remembers the physical prefix that certified
this local observation. The log position counts requested operations. -/
def markedAt (localL : GName) (k : KVNames) (j n : Nat) : IProp GF :=
  if k.lm = .revocable then iprop(∃ A, leaseTags.receipt localL j A ∗
    ⌜n ≤ (opsOf (A.map EntryModel.toLE)).length⌝) else iprop(True)

instance markedAt_persistent (localL : GName) (k : KVNames) (j n : Nat) :
    Persistent (markedAt (GF := GF) localL k j n) := by
  unfold markedAt; split <;> infer_instance

instance markedAt_timeless (localL : GName) (k : KVNames) (j n : Nat) :
    Timeless (markedAt (GF := GF) localL k j n) := by
  unfold markedAt; split <;> infer_instance

def covers (localL : GName) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(∃ (P : List EntryModel) (j : Nat), ⌜H <+: P ∧ validLog k P⌝ ∗ monoListLbOwn k.rlog P ∗
    lease.leaseIdsAt localL j (kvLeases k P).ids ∗ markedAt localL k j P.length)

instance covers_persistent (localL : GName) (k : KVNames) (H : List EntryModel) :
    Persistent (covers (GF := GF) localL k H) := by unfold covers; infer_instance

def floorBody (γ : GName) (k : KVNames) (H₀ : List EntryModel) (n : authon.MemberFloorNames) : IProp GF :=
  iprop((∃ H, member γ k H ∗
    ((⌜H = H₀⌝ ∗ dghostVar n.phase (.own 1) (none : Option GName)) ∨
      ∃ localL : GName, dghostVar n.phase .discard (some localL) ∗ token n.start ∗ covers localL k H)) ∨
    crashed ∗ token n.stop)

instance floorBody_timeless (γ : GName) (k : KVNames) (H₀ : List EntryModel)
    (n : authon.MemberFloorNames) : Timeless (floorBody (GF := GF) γ k H₀ n) := by
  unfold floorBody covers member lease.leaseIdsAt lease.lessorAt; infer_instance

def floorStart (γ : GName) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(∃ n, inv floorN (floorBody γ k H n) ∗ token n.start)

def floorCrash (γ : GName) (k : KVNames) : IProp GF :=
  iprop(∃ n H, inv floorN (floorBody γ k H n) ∗ token n.stop)

def floorLive (γ : GName) (k : KVNames) (localL : GName) : IProp GF :=
  iprop(∃ n H, inv floorN (floorBody γ k H n) ∗ dghostVar n.phase .discard (some localL))

instance floorLive_persistent (γ : GName) (k : KVNames) (localL : GName) :
    Persistent (floorLive (GF := GF) γ k localL) := by unfold floorLive; infer_instance

/-- The run receives a persistent log bound and a startup token. Its crash
handler retains the unique right to recover the bound. -/
theorem memberFloor_alloc (γ : GName) (k : KVNames) (H : List EntryModel) :
    member (GF := GF) γ k H ⊢ |={⊤}=>
      monoListLbOwn k.rlog H ∗ floorStart γ k H ∗ floorCrash γ k := by
  iintro Hf
  iunfold member at Hf
  icases Hf with ⟨%γr, #Hp, #HL, Ha⟩
  ihave Hf : member γ k H $$ [Ha]
  · iunfold member; iexists γr; iframe Hp HL Ha
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%φ, Hph⟩
  imod token_alloc (GF := GF) with ⟨%s, Hs⟩
  imod token_alloc (GF := GF) with ⟨%t, Ht⟩
  let n : authon.MemberFloorNames := ⟨φ, s, t⟩
  imod inv_alloc floorN ⊤ (floorBody γ k H n) $$ [Hf Hph] with #Hinv
  · inext; iunfold floorBody; ileft; iexists H
    isplitl [Hf]
    · iexact Hf
    ileft
    isplitr
    · ipureintro; rfl
    iexact Hph
  imodintro
  iframe HL
  isplitl [Hs]
  · iunfold floorStart; iexists n; iframe Hinv; iexact Hs
  · iunfold floorCrash; iexists n, H; iframe Hinv; iexact Ht

/-- Recover the authority even if the member crashed before readiness. -/
theorem memberFloor_crash (γ : GName) (k : KVNames) :
    floorCrash (GF := GF) γ k ∗ crashed ⊢ |={⊤}=> ∃ H, member γ k H := by
  unfold floorCrash
  iintro ⟨⟨%n, %H₀, #Hi, Ht⟩, #Hc⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, -⟩ | ⟨-, Ht'⟩)
  · imod Hcl $$ [Ht] with -
    · inext; iunfold floorBody; iright; iframe Hc Ht
    imodintro; iexists H; iexact Hf
  · iexfalso; iapply token_exclusive $$ Ht Ht'

theorem memberFloor_start (γ : GName) (k : KVNames) (H₀ : List EntryModel)
    (localL : GName) :
    floorStart (GF := GF) γ k H₀ ∗ notCrashed ∗ covers localL k H₀ ⊢
      |={⊤}=> notCrashed ∗ floorLive γ k localL := by
  unfold floorStart
  iintro ⟨⟨%n, #Hi, Hs⟩, Hnc, #HL⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, (⟨%heq, Hph⟩ | ⟨%γ', -, Hs', -⟩)⟩ | ⟨#Hcr, -⟩)
  · subst H
    imod dghostVar_update (some localL) n.phase none $$ Hph with Hph
    imod dghostVar_persist n.phase 1 (some localL) $$ Hph with #Hph
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold floorBody; ileft; iexists H₀; iframe Hf
      iright; iexists localL; iframe Hph Hs
      iexact HL
    imodintro; iframe Hnc
    iunfold floorLive; iexists n, H₀; iframe Hi Hph
  · iexfalso; iapply token_exclusive $$ Hs Hs'
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

private theorem memberFloor_live (γ : GName) (k : KVNames) (localL : GName)
    (E : CoPset) (hE : ↑floorN ⊆ E) (P : IProp GF) :
    floorLive γ k localL ∗ notCrashed ∗
      (∀ H, member γ k H ∗ covers localL k H ==∗
        ∃ A, member γ k A ∗ covers localL k A ∗ P) ⊢
      |={E}=> notCrashed ∗ P := by
  unfold floorLive
  iintro ⟨⟨%n, %H₀, #Hi, #Hph⟩, Hnc, Hk⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, (⟨-, Hph'⟩ | ⟨%γ', #Hph', Hs, #HL⟩)⟩ | ⟨#Hcr, -⟩)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    contradiction
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    have he : localL = γ' := Option.some.inj h
    ispecialize Hk $$ %H
    imod Hk $$ [Hf] with ⟨%A, Hf, #HA, HP⟩
    · iframe Hf; rw [he]; iexact HL
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold floorBody; ileft; iexists A; iframe Hf
      iright; iexists localL; iframe Hph Hs HA
    imodintro; iframe Hnc HP
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr


theorem observe (γ : GName) (k : KVNames) (localL : GName) (L : List EntryModel)
    (hv : validLog k L) (E : CoPset) (hE : ↑floorN ⊆ E) :
    floorLive (GF := GF) γ k localL ∗ notCrashed ∗ monoListLbOwn k.rlog L ∗
      (∃ j, lease.leaseIdsAt localL j (kvLeases k L).ids ∗ markedAt localL k j L.length) ⊢
      |={E}=> notCrashed ∗ seen γ L.length := by
  iintro ⟨#Hlive, Hnc, #HL, %j, #Hj, #Hmark⟩
  iapply memberFloor_live γ k localL E hE
  iframe Hlive Hnc
  iintro %H ⟨Hf, #HC⟩
  imod member_observe γ k H L $$ [$Hf $HL] with ⟨#Hs, %P, Hf, %hp⟩
  imodintro; iexists P; iframe Hf Hs
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · iexact HC
  · iunfold covers; iexists P, j; iframe HL Hj Hmark; ipureintro; exact ⟨List.prefix_rfl, hv⟩

theorem local_floor (γ : GName) (k : KVNames) (localL : GName) (i : Nat)
    (E : CoPset) (hE : ↑floorN ⊆ E) :
    floorLive (GF := GF) γ k localL ∗ notCrashed ∗ seen γ i ⊢ |={E}=> notCrashed ∗
      ∃ (P : List EntryModel) (j : Nat), ⌜i ≤ P.length ∧ validLog k P⌝ ∗ monoListLbOwn k.rlog P ∗
        lease.leaseIdsAt localL j (kvLeases k P).ids ∗ markedAt localL k j P.length := by
  iintro ⟨#Hlive, Hnc, #Hs⟩
  iapply memberFloor_live γ k localL E hE
  iframe Hlive Hnc
  iintro %H ⟨Hf, #HC⟩
  ihave ⟨Hf, %hi⟩ := member_seen γ k H i $$ [$Hf $Hs]
  imodintro; iexists H; iframe Hf HC
  iunfold covers at HC
  icases HC with ⟨%P, %j, %hp, #HP, #Hj, #Hmark⟩
  iexists P, j; iframe HP Hj Hmark; ipureintro
  exact ⟨Nat.le_trans hi hp.1.length_le, hp.2⟩

theorem granted_prefix (γ : GName) (k : KVNames) (i : Nat) (id : w64)
    (E : CoPset) (hE : ↑viewN ⊆ E) :
    stable (GF := GF) γ k ∗ lease.leaseGrantedAt γ i id ⊢ |={E}=> seen γ i ∗
      ∃ L, monoListLbOwn k.rlog L ∗ ⌜L.length = i ∧ id ∈ (kvLeases k L).ids⌝ := by
  unfold stable histInv lease.leaseGrantedAt
  iintro ⟨⟨%γr, #Hp, -, #Hi, -⟩, -, %σ, %hl, #Hat⟩
  ihave #Hidx := at_idx γ γr i σ $$ [$Hp $Hat]
  iinv Hi with ⟨%M, >%hm, >#HM, >#Hcap, >Hh⟩ Hcl
  ihave %hi := mono_list_auth_idx_lookup γr.1 1 _ _ _ $$ Hh Hidx
  imod Hcl $$ [Hh] with -
  · inext; iexists M; iframe HM Hcap Hh; ipureintro; exact hm
  have h := (List.getElem?_eq_some_iff.mp hi).choose
  rw [history_length] at h
  rw [snapshot_at k M i σ hi] at hl
  imodintro; isplitr
  · iunfold seen; iexists γr; iframe Hp; iapply monoNatLbOwn_le i (by omega : i ≤ M.length) $$ Hcap
  iexists M.take i; isplitr
  · iapply monoListLbOwn_le _ (List.take_prefix i M) $$ HM
  ipureintro; exact ⟨by rw [List.length_take, Nat.min_eq_left (by omega)], (snap_mem _ _ _).mp hl⟩

/-- A grant acknowledged by any generation can be used to query this one.
In monotone mode every later table contains the id, including the first
table this generation published after catching up. -/
theorem granted_local (γ : GName) (k : KVNames) (localL : GName) (i : Nat) (id : w64)
    (hm : k.lm = .mono) (E : CoPset) (hV : ↑viewN ⊆ E) (hF : ↑floorN ⊆ E) :
    stable (GF := GF) γ k ∗ floorLive γ k localL ∗ lease.lessorModeIs localL true ∗
      notCrashed ∗ lease.leaseGrantedAt γ i id ⊢
      |={E}=> notCrashed ∗ ∃ j, lease.leaseGrantedAt localL j id := by
  iintro ⟨#Hs, #Hlive, #Hmode, Hnc, #Hi⟩
  imod granted_prefix γ k i id E hV $$ [$Hs $Hi] with ⟨#Hseen, %L, #HL, %hl⟩
  imod local_floor γ k localL i E hF $$ [$Hlive $Hnc $Hseen] with ⟨Hnc, %P, %j, %hp, #HP, #Hj, -⟩
  ihave %hc := mono_list_lb_valid k.rlog L P $$ HL HP
  have hLP : L <+: P := by
    rcases hc with h | h
    · exact h
    have hlen : L.length = P.length := Nat.le_antisymm (hl.1.symm ▸ hp.1) h.length_le
    have he := List.prefix_iff_eq_take.mp h
    rw [← hlen, List.take_length] at he
    rw [he]; exact List.prefix_rfl
  have hm' : id ∈ (kvLeases k P).ids := by
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hl.2
    exact List.mem_map.mpr ⟨p, mono_mem k hLP hm hp.2 p h, rfl⟩
  iunfold lease.leaseIdsAt at Hj
  icases Hj with ⟨%σ, %hσ, #Hat⟩
  imodintro; iframe Hnc; iexists j
  iunfold lease.leaseGrantedAt; iframe Hmode; iexists σ; iframe Hat
  ipureintro; exact (hσ.2 id).mp hm'

end Perennial.EtcdGrove.etcd_dist.leaseview
