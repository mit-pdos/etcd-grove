/- A member uses fresh auth names on every restart. Its address keeps a single
publication bound across generations. A log prefix H witnesses that bound,
so the next generation can publish above H before it begins serving.

The generation slot has three states. Before readiness, the startup token
guards activation. While serving, the phase cell names the current auth
store's publication counter. Only a crash can take the bound out again. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] {GF : BundledGFunctors}

def floorIdx (k : KVNames) (H : List EntryModel) : Nat :=
  (srvHist k H).length - 1

theorem floorIdx_mono (k : KVNames) {H A : List EntryModel} (h : H <+: A) :
    floorIdx k H ≤ floorIdx k A :=
  Nat.sub_le_sub_right (srvHist_prefix k H A h).length_le _

def memberFloor [AllG GF] (γ : auth.AuthNames) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(auth.authPubAuth γ (floorIdx k H) ∗ monoListLbOwn k.rlog H)

instance memberFloor_timeless [AllG GF] (γ : auth.AuthNames) (k : KVNames) (H : List EntryModel) :
    Timeless (memberFloor (GF := GF) γ k H) := by
  unfold memberFloor auth.authPubAuth; infer_instance

variable [GooseSemantics] [GooseInterp] [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF]

theorem memberFloor_init (γ : auth.AuthNames) (k : KVNames) :
    authNamesFreshG (GF := GF) γ ⊢ |={⊤}=>
      memberFloor γ k [] ∗ monoListAuthOwn γ.hist 1 [auth.bootState] := by
  unfold authNamesFreshG memberFloor auth.authPubAuth
  iintro ⟨Hh, -, -, -, Hp, -⟩
  imod (monoListLbOwn_nil (GF := GF) (A := EntryModel) k.rlog) with HL
  imod mono_nat_own_update (floorIdx k []) (Nat.zero_le _) $$ Hp with ⟨Hp, -⟩
  imodintro
  iframe Hh Hp HL

structure MemberFloorNames where
  phase : GName
  start : GName
  stop : GName

def floorBody (γ : auth.AuthNames) (k : KVNames) (H₀ : List EntryModel) (n : MemberFloorNames) :
    IProp GF :=
  iprop((∃ H, memberFloor γ k H ∗
    ((⌜H = H₀⌝ ∗ dghostVar n.phase (.own 1) (none : Option GName)) ∨
     ∃ γa : auth.AuthNames, dghostVar n.phase .discard (some γa.pub) ∗ token n.start ∗
       auth.authPubLb γa (floorIdx k H))) ∨ crashed ∗ token n.stop)

instance floorBody_timeless (γ : auth.AuthNames) (k : KVNames) (H₀ : List EntryModel)
    (n : MemberFloorNames) : Timeless (floorBody (GF := GF) γ k H₀ n) := by
  unfold floorBody auth.authPubLb; infer_instance

def floorStart (γ : auth.AuthNames) (k : KVNames) (H : List EntryModel) : IProp GF :=
  iprop(∃ n, inv authTieN (floorBody γ k H n) ∗ token n.start)

def floorCrash (γ : auth.AuthNames) (k : KVNames) : IProp GF :=
  iprop(∃ n H, inv authTieN (floorBody γ k H n) ∗ token n.stop)

def floorLive (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames) : IProp GF :=
  iprop(∃ n H, inv authTieN (floorBody γ k H n) ∗ dghostVar n.phase .discard (some γa.pub))

instance floorLive_persistent (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames) :
    Persistent (floorLive (GF := GF) γ k γa) := by unfold floorLive; infer_instance

/-- The run receives a persistent log bound and a startup token. Its crash
handler retains the unique right to recover the bound. -/
theorem memberFloor_alloc (γ : auth.AuthNames) (k : KVNames) (H : List EntryModel) :
    memberFloor (GF := GF) γ k H ⊢ |={⊤}=>
      monoListLbOwn k.rlog H ∗ floorStart γ k H ∗ floorCrash γ k := by
  iintro Hf
  iunfold memberFloor at Hf
  icases Hf with ⟨Hp, #HL⟩
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%φ, Hph⟩
  imod token_alloc (GF := GF) with ⟨%s, Hs⟩
  imod token_alloc (GF := GF) with ⟨%t, Ht⟩
  let n : MemberFloorNames := ⟨φ, s, t⟩
  imod inv_alloc authTieN ⊤ (floorBody γ k H n) $$ [Hp Hph] with #Hinv
  · inext; iunfold floorBody; ileft; iexists H
    isplitl [Hp]
    · iunfold memberFloor; iframe Hp HL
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
theorem memberFloor_crash (γ : auth.AuthNames) (k : KVNames) :
    floorCrash (GF := GF) γ k ∗ crashed ⊢ |={⊤}=> ∃ H, memberFloor γ k H := by
  unfold floorCrash
  iintro ⟨⟨%n, %H₀, #Hi, Ht⟩, #Hc⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, -⟩ | ⟨-, Ht'⟩)
  · imod Hcl $$ [Ht] with -
    · inext; iunfold floorBody; iright; iframe Hc Ht
    imodintro; iexists H; iexact Hf
  · iexfalso; iapply token_exclusive $$ Ht Ht'

theorem memberFloor_start (γ : auth.AuthNames) (k : KVNames) (H₀ A : List EntryModel)
    (γa : auth.AuthNames) (h : H₀ <+: A) :
    floorStart (GF := GF) γ k H₀ ∗ notCrashed ∗ auth.authPubLb γa (floorIdx k A) ⊢
      |={⊤}=> notCrashed ∗ floorLive γ k γa := by
  unfold floorStart
  iintro ⟨⟨%n, #Hi, Hs⟩, Hnc, #HL⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, (⟨%heq, Hph⟩ | ⟨%γ', -, Hs', -⟩)⟩ | ⟨#Hcr, -⟩)
  · subst H
    imod dghostVar_update (some γa.pub) n.phase none $$ Hph with Hph
    imod dghostVar_persist n.phase 1 (some γa.pub) $$ Hph with #Hph
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold floorBody; ileft; iexists H₀; iframe Hf
      iright; iexists γa; iframe Hph Hs
      iapply auth.authPubLb_le γa _ (floorIdx_mono k h) $$ HL
    imodintro; iframe Hnc
    iunfold floorLive; iexists n, H₀; iframe Hi Hph
  · iexfalso; iapply token_exclusive $$ Hs Hs'
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

private theorem memberFloor_live (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames)
    (E : CoPset) (hE : ↑authTieN ⊆ E) (P : IProp GF) :
    floorLive γ k γa ∗ notCrashed ∗
      (∀ H, memberFloor γ k H ∗ auth.authPubLb γa (floorIdx k H) ==∗
        ∃ A, memberFloor γ k A ∗ auth.authPubLb γa (floorIdx k A) ∗ P) ⊢
      |={E}=> notCrashed ∗ P := by
  unfold floorLive
  iintro ⟨⟨%n, %H₀, #Hi, #Hph⟩, Hnc, Hk⟩
  iinv Hi with >H Hcl
  iunfold floorBody at H
  icases H with (⟨%H, Hf, (⟨-, Hph'⟩ | ⟨%γ', #Hph', Hs, #HL⟩)⟩ | ⟨#Hcr, -⟩)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    contradiction
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    have he : γa.pub = γ'.pub := Option.some.inj h
    ispecialize Hk $$ %H
    imod Hk $$ [Hf] with ⟨%A, Hf, #HA, HP⟩
    · iframe Hf; iunfold auth.authPubLb; iunfold auth.authPubLb at HL; rw [he]; iexact HL
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold floorBody; ileft; iexists A; iframe Hf
      iright; iexists γa; iframe Hph Hs HA
    imodintro; iframe Hnc HP
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- A bound received from a client holds in this live generation. -/
theorem memberFloor_watch_mask (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames) (i : Nat)
    (E : CoPset) (hE : ↑authTieN ⊆ E) :
    floorLive (GF := GF) γ k γa ∗ notCrashed ∗ auth.authPubLb γ i ⊢
      |={E}=> notCrashed ∗ auth.authPubLb γa i := by
  iintro ⟨#Hlive, Hnc, #Hlb⟩
  iapply memberFloor_live γ k γa E hE
  iframe Hlive Hnc
  iintro %H ⟨Hf, #HL⟩
  iunfold memberFloor at Hf
  icases Hf with ⟨Hp, #HH⟩
  ihave %hi := auth.authPubAuth_lb_le γ _ i $$ [Hp Hlb]
  · iframe Hp Hlb
  imodintro; iexists H
  isplitl [Hp]
  · iunfold memberFloor; iframe Hp HH
  iframe HL
  iapply auth.authPubLb_le γa i hi $$ HL

theorem memberFloor_watch (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames) (i : Nat) :
    floorLive (GF := GF) γ k γa ∗ notCrashed ∗ auth.authPubLb γ i ⊢
      |={⊤}=> notCrashed ∗ auth.authPubLb γa i :=
  memberFloor_watch_mask γ k γa i ⊤ (fun _ _ => CoPset.mem_full)

/-- Publish a bound for clients, keeping the larger index if reads race. -/
theorem memberFloor_read_mask (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames)
    (A : List EntryModel)
    (E : CoPset) (hE : ↑authTieN ⊆ E) :
    floorLive (GF := GF) γ k γa ∗ notCrashed ∗ monoListLbOwn k.rlog A ∗
      auth.authPubLb γa (floorIdx k A) ⊢ |={E}=> notCrashed ∗ auth.authPubLb γ (floorIdx k A) := by
  iintro ⟨#Hlive, Hnc, #HA, #HL⟩
  iapply memberFloor_live γ k γa E hE
  iframe Hlive Hnc
  iintro %H ⟨Hf, #HHpub⟩
  iunfold memberFloor at Hf
  icases Hf with ⟨Hp, #HH⟩
  ihave %hc := mono_list_lb_valid k.rlog H A $$ HH HA
  rcases hc with h | h
  · iunfold auth.authPubAuth at Hp
    imod mono_nat_own_update _ (floorIdx_mono k h) $$ Hp with ⟨Hp, #Hlb⟩
    imodintro; iexists A
    isplitl [Hp]
    · iunfold memberFloor; iunfold auth.authPubAuth; iframe Hp HA
    iframe HL; iunfold auth.authPubLb; iexact Hlb
  · icases auth.authPubAuth_lb γ _ $$ Hp with ⟨Hp, #Hlb⟩
    imodintro; iexists H
    isplitl [Hp]
    · iunfold memberFloor; iframe Hp HH
    iframe HHpub
    iapply auth.authPubLb_le γ _ (floorIdx_mono k h) $$ Hlb

theorem memberFloor_read (γ : auth.AuthNames) (k : KVNames) (γa : auth.AuthNames)
    (A : List EntryModel) :
    floorLive (GF := GF) γ k γa ∗ notCrashed ∗ monoListLbOwn k.rlog A ∗
      auth.authPubLb γa (floorIdx k A) ⊢ |={⊤}=> notCrashed ∗ auth.authPubLb γ (floorIdx k A) :=
  memberFloor_read_mask γ k γa A ⊤ (fun _ _ => CoPset.mem_full)

end Perennial.EtcdGrove.etcd_dist.authon
