/- The client-visible history is a prefix of the canonical history of the
cluster's requested log. The invariant outlives any one server. Its namespace
is covered by the same mask used to read a local auth history. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthMemberFloor

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors}

section global
variable [G : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

def stableHist (γ : auth.AuthNames) (k : KVNames) : IProp GF :=
  inv authTieN iprop(∃ L, monoListLbOwn k.rlog L ∗ monoListAuthOwn γ.hist 1 (srvHist k L))

instance stableHist_persistent (γ : auth.AuthNames) (k : KVNames) :
    Persistent (stableHist (GF := GF) γ k) := by unfold stableHist; infer_instance

end global

variable [hG : HeapGS HasLC.hasLC GF]

theorem stableHist_init (γ : auth.AuthNames) (k : KVNames) :
    monoListAuthOwn (GF := GF) γ.hist 1 [auth.bootState] ⊢ |={⊤}=> stableHist γ k := by
  iintro Hh
  imod monoListLbOwn_nil (GF := GF) (A := EntryModel) k.rlog with #Hl
  have h : [auth.bootState] <+: srvHist k [] := (List.prefix_cons_inj _).mpr List.nil_prefix
  imod monoListAuthOwn_update _ h $$ Hh with ⟨Hh, -⟩
  unfold stableHist
  iapply inv_alloc
  inext; iexists []; iframe Hl Hh

/-- Split the start's unused fresh auth names into the two resources shared
across restarts. Only the publication counter needs a crash handler. -/
theorem memberFloorAndHist_init (γ : auth.AuthNames) (k : KVNames) :
    authNamesFreshG (GF := GF) γ ⊢ |={⊤}=> memberFloor γ k [] ∗ stableHist γ k := by
  iintro H
  imod memberFloor_init γ k $$ H with ⟨Hf, Hh⟩
  imod stableHist_init γ k $$ Hh with #Hs
  imodintro; iframe Hf Hs

theorem stableHist_extend (γ : auth.AuthNames) (k : KVNames) (L : List EntryModel)
    (E : CoPset) (hE : ↑authTieN ⊆ E) :
    stableHist (GF := GF) γ k ∗ monoListLbOwn k.rlog L ⊢
      |={E}=> monoListLbOwn γ.hist (srvHist k L) := by
  unfold stableHist
  iintro ⟨#Hi, #HL⟩
  iinv Hi with ⟨%M, >#HM, >Hh⟩ Hcl
  ihave %hc := mono_list_lb_valid k.rlog M L $$ HM HL
  rcases hc with h | h
  · imod monoListAuthOwn_update _ (srvHist_prefix k h) $$ Hh with ⟨Hh, #Hlb⟩
    imod Hcl $$ [Hh] with -
    · inext; iexists L; iframe HL Hh
    imodintro; iexact Hlb
  · ihave #Hlb := monoListLbOwn_get γ.hist 1 _ $$ Hh
    imod Hcl $$ [Hh] with -
    · inext; iexists M; iframe HM Hh
    imodintro
    iapply monoListLbOwn_le _ (srvHist_prefix k h) $$ Hlb

theorem stableHist_floor (γ : auth.AuthNames) (k : KVNames) (L₀ L : List EntryModel)
    (i : Nat) (hL : L₀ <+: L) :
    stableHist (GF := GF) γ k ∗ monoListLbOwn k.rlog L ∗ auth.authStateAt γ i (kvAuth k L) ⊢
      □ (∀ (E : CoPset) (j : Nat) (st : auth.AuthState), ⌜authTieReadMask ⊆ E ∧ i ≤ j⌝ -∗
        auth.authStateAt γ j st ={E}=∗
        ∃ L', ⌜L₀ <+: L' ∧ st = kvAuth k L'⌝ ∗ monoListLbOwn k.rlog L') := by
  iintro ⟨#Hi, #HL, #Hidx⟩
  iintro !> %E %j %st %he #Hj
  have hE := (authTieReadMask_sub E he.1).2.2.2.1
  unfold stableHist auth.authStateAt
  icases Hidx with ⟨#Hidx, -⟩
  icases Hj with ⟨#Hj, -⟩
  iinv Hi with ⟨%M, >#HM, >Hh⟩ Hcl
  ihave %hi := mono_list_auth_idx_lookup γ.hist 1 _ _ _ $$ Hh Hidx
  ihave %hj := mono_list_auth_idx_lookup γ.hist 1 _ _ _ $$ Hh Hj
  imod Hcl $$ [Hh] with -
  · inext; iexists M; iframe HM Hh
  ihave %hc := mono_list_lb_valid k.rlog L M $$ HL HM
  imodintro
  rcases hist_floor_witness k L M i j st hc hi hj he.2 with hst | ⟨L', hLL', hL'M, hst⟩
  · iexists L; iframe HL; ipureintro; exact ⟨hL, hst⟩
  · iexists L'
    isplitr
    · ipureintro; exact ⟨hL.trans hLL', hst⟩
    iapply monoListLbOwn_le _ hL'M $$ HM

/-- The history tie used in both Range and Txn replies. Its proof needs
only the stable history and works after the serving generation has stopped. -/
theorem stableHist_tie (γ : auth.AuthNames) (k : KVNames) :
    stableHist (GF := GF) γ k ⊢
      □ ∀ (E : CoPset) (L₀ L : List EntryModel) (i j : Nat) (st : auth.AuthState),
        ⌜authTieReadMask ⊆ E ∧ L₀ <+: L ∧ i ≤ j⌝ -∗
        monoListLbOwn k.rlog L -∗ auth.authStateAt γ i (kvAuth k L) -∗
        auth.authStateAt γ j st ={E}=∗
        ∃ L' : List EntryModel, ⌜L₀ <+: L' ∧ st = kvAuth k L'⌝ ∗ monoListLbOwn k.rlog L' := by
  iintro #Hstable !> %E %L₀ %L %i %j %st %h #HL #Hi #Hj
  ihave #Hfloor := stableHist_floor γ k L₀ L i h.2.1 $$ [Hstable HL Hi]
  · iframe Hstable HL Hi
  iapply Hfloor $$ %E %j %st %(And.intro h.1 h.2.2) Hj

end Perennial.EtcdGrove.etcd_dist.authon
