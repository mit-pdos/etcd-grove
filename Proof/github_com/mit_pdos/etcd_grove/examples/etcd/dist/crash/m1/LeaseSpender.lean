/- A revocable lease claim is spent once per member, even across crashes.
The member's registration and its authority survive. The live thread
carries a half share of the claim counter. The crash handler alone holds
the token to recover the row. Each advancement keeps a receipt for the
committed prefix in the member's floor registry, so a crash during a
later startup cannot invalidate the support for the last spent claim. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorReg

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist.Skel backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

def spN : Namespace := nroot .@ "lease_spender"

/-- The row and its durable support. An unspent row needs no committed index. -/
def spSaved (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) : IProp GF :=
  iprop(spRow k id a f ∗ (⌜f = 0⌝ ∨ ∃ (P : List EntryModel) (old : GName),
    srvRLogLb γ P ∗ floorMem reg old ∗ monoNatLbOwn old P.length ∗ ⌜f = uint.nat (kvClaim k P)⌝))

def spBody (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg live stop : GName) : IProp GF :=
  iprop((∃ f, spSaved γ k id a reg f ∗ ghostVar live (1 : Qp).half f) ∨ crashed ∗ token stop)

instance spBody_timeless (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg live stop : GName) :
    Timeless (spBody (GF := GF) γ k id a reg live stop) := by
  unfold spBody spSaved spRow floorMem; infer_instance

def spLive (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) : IProp GF :=
  iprop(∃ live stop, inv spN (spBody γ k id a reg live stop) ∗ ghostVar live (1 : Qp).half f)

def spCrash (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) : IProp GF :=
  iprop(∃ live stop, inv spN (spBody γ k id a reg live stop) ∗ token stop)

theorem spSaved_alloc (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) :
    spSaved (GF := GF) γ k id a reg f ⊢ |={⊤}=> spLive γ k id a reg f ∗ spCrash γ k id a reg := by
  iintro Hs
  imod ghostVar_alloc (GF := GF) f with ⟨%live, Hlive⟩
  icases (ghostVar_split_half live 1 f).1 $$ Hlive with ⟨H1, H2⟩
  imod token_alloc (GF := GF) with ⟨%stop, Hstop⟩
  imod inv_alloc spN ⊤ (spBody γ k id a reg live stop) $$ [Hs H1] with #Hi
  · inext; iunfold spBody; ileft; iexists f; iframe Hs H1
  imodintro
  isplitl [H2]
  · iunfold spLive; iexists live, stop; iframe Hi H2
  · iunfold spCrash; iexists live, stop; iframe Hi Hstop

/-- The member relinquishes the registration right on its first boot. -/
theorem spLive_register [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) (h : k.lm = .revocable) :
    kvInv (GF := GF) γ k ∗ spRight k id ⊢ |={⊤}=> ∃ a, spLive γ k id a reg 0 ∗ spCrash γ k id a reg := by
  iintro ⟨#Hi, Hr⟩
  imod kvInv_spRegister γ k id ⊤ (fun _ _ => CoPset.mem_full) h $$ Hi Hr with ⟨%a, Hr⟩
  imod spSaved_alloc γ k id a reg 0 $$ [Hr] with H
  · iunfold spSaved; iframe Hr; ileft; ipureintro; rfl
  imodintro; iexists a; iexact H

theorem spCrash_take (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) :
    spCrash (GF := GF) γ k id a reg ∗ crashed ⊢ |={⊤}=> ∃ f, spSaved γ k id a reg f := by
  unfold spCrash
  iintro ⟨⟨%live, %stop, #Hi, Hstop⟩, #Hc⟩
  iinv Hi with >Hb Hclose
  iunfold spBody at Hb
  icases Hb with (⟨%f, Hs, -⟩ | ⟨-, Hstop'⟩)
  · imod Hclose $$ [Hstop] with -
    · inext; iunfold spBody; iright; iframe Hc Hstop
    imodintro; iexists f; iexact Hs
  · iexfalso; iapply token_exclusive $$ Hstop Hstop'

theorem spSaved_congr (γ : ServerRaftNames) {k k' : KVNames} (id : w64) (a reg : GName) (f : Nat)
    (h : kvCongr k k') :
    spSaved (GF := GF) γ k id a reg f = spSaved γ k' id a reg f := by
  obtain ⟨-, hc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  unfold spSaved spRow kvClaim; rw [hc, ht]

/-- The part of the retired state needed when the constructor learns its applied log. -/
def spBound (γ : ServerRaftNames) (k : KVNames) (d : DA) (f : Nat) : IProp GF :=
  iprop(⌜f = 0⌝ ∨ ∃ P : List EntryModel, srvRLogLb γ P ∗
    ⌜floorDB d P.length ∧ f = uint.nat (kvClaim k P)⌝)

instance spBound_persistent (γ : ServerRaftNames) (k : KVNames) (d : DA) (f : Nat) :
    Persistent (spBound (GF := GF) γ k d f) := by
  unfold spBound; infer_instance

theorem spSaved_boot (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat)
    (dir cur : GName) (d : DA) (pw : Prop) :
    spSaved (GF := GF) γ k id a reg f ∗ floorReg reg dir cur ∗ floorRet cur d pw ⊢ |={⊤}=>
      floorReg reg dir cur ∗ spLive γ k id a reg f ∗ spCrash γ k id a reg ∗ spBound γ k d f := by
  iintro ⟨Hs, Hg, #Hret⟩
  iunfold spSaved at Hs
  icases Hs with ⟨Hr, (%hz | ⟨%P, %old, #HP, #Hm, #HL, %hf⟩)⟩
  · imod spSaved_alloc γ k id a reg f $$ [Hr] with ⟨Hv, Hc⟩
    · iunfold spSaved; iframe Hr; ileft; ipureintro; exact hz
    imodintro; iframe Hg Hv Hc; iunfold spBound; ileft; ipureintro; exact hz
  imod floorReg_db ⊤ (fun _ _ => CoPset.mem_full) reg dir cur old d pw P.length
    $$ [$Hg $Hret $Hm $HL] with ⟨Hg, %h⟩
  imod spSaved_alloc γ k id a reg f $$ [Hr] with ⟨Hv, Hc⟩
  · iunfold spSaved; iframe Hr; iright; iexists P, old; iframe HP Hm HL; ipureintro; exact hf
  imodintro; iframe Hg Hv Hc
  iunfold spBound; iright; iexists P; iframe HP; ipureintro; exact ⟨h, hf⟩

/-- The recovered claim is at least the last claim spent by this member. -/
theorem spBound_restart [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
    (γ : ServerRaftNames) (k : KVNames) (d : DA) (f : Nat)
    (D : Data) (A : List EntryModel)
    (hd : d.db = some D) (hn : uint.nat (metaIdx D) ≤ A.length) (hA : A.length < 2 ^ 64) :
    spBound (GF := GF) γ k d f ∗ srvRLogLb γ A ⊢ ⌜f ≤ uint.nat (kvClaim k A)⌝ := by
  unfold spBound
  iintro ⟨(%hz | ⟨%P, #HP, %h⟩), #HA⟩
  · ipureintro; omega
  have hlen : P.length ≤ A.length := by
    rcases h.1 with h0 | ⟨D', he, h'⟩
    · omega
    · have hD : D' = D := Option.some.inj (he.symm.trans hd)
      subst D'; omega
  ihave %hp := srvRLogLb_prefix γ P A $$ []
  · iframe HP HA
  have hp' : P <+: A := by
    rcases hp with hp | hp
    · exact hp
    · rw [hp.eq_of_length_le hlen]; exact List.prefix_refl _
  ipureintro; rw [h.2]; have := kvClaim_mono_prefix k P A hp' hA; word

theorem floorInvB_current (reg dir data cur : GName) :
    floorInvB (GF := GF) reg dir data cur ⊢ floorMem reg cur := by
  unfold floorInvB
  iintro ⟨%S, -, %h, #H⟩
  ihave ⟨#Hm, -⟩ := H $$ %cur %h
  iexact Hm

/-- After ForceCommit, transfer the durable floor receipt and the new
spender authority to the invariant in the same update as the promotion. -/
theorem spLive_spend [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg cap : GName) (f : Nat)
    (P Pc : List EntryModel) (c : Nat) (j : w64) (γl : GName) (h : k.lm = .revocable)
    (hx : (c, id, j) ∈ claimsOf k Pc) (hc : uint.nat (kvClaim k Pc) = c)
    (heq : srvEqv γ P Pc) (hcP : uint.nat (kvClaim k P) = c) (hf : f < c) :
    kvInv (GF := GF) γ k ∗ monoListLbOwn k.rlog Pc ∗ srvRLogLb γ P ∗
      floorMem reg cap ∗ monoNatLbOwn cap P.length ∗ notCrashed ∗ spLive γ k id a reg f ⊢ |={⊤}=>
      notCrashed ∗ spLive γ k id a reg c ∗ c ↪[k.lt.eo]□ (some γl : Option GName) ∗
      ∃ (n : w64) (τp : Rat), ⌜uint.nat n = c⌝ ∗ promoRecK k n τp γl ∗ realTimeLbK k τp ∗
        leasetiming.clockTieX k := by
  have hp : (↑promoN : CoPset) ⊆ ⊤ \ ↑spN :=
    mask_ndot_ne' nroot "lease_promo" "lease_spender" (by decide)
  have hk : (↑kvMainN : CoPset) ⊆ (⊤ \ ↑spN) \ ↑promoN := by
    intro x hx
    exact (Perennial.mask_ndot_ne2 nroot "server_kv" "lease_spender" "lease_promo" (by decide) (by decide)) x (kvMainN_sub x hx)
  have hsp : (↑spN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  unfold spLive
  iintro ⟨#Hi, #Hlb, #HP, #Hmem, #Hcap, Hnc, %live, %stop, #Hv, Ht⟩
  iinv Hv with >Hb Hclose
  iunfold spBody at Hb
  icases Hb with (⟨%g, Hs, Ht'⟩ | ⟨#Hcr, -⟩)
  · ihave %he := ghostVar_agree live _ _ _ _ $$ Ht Ht'
    subst g
    iunfold spSaved at Hs
    icases Hs with ⟨Hr, -⟩
    ihave Hsp := kvInv_claimSpendRecAt _ hk hp γ k P Pc c id j h hx hc heq $$ Hi Hlb HP
    imod Hsp $$ %a %γl %f %hf Hr with ⟨Hr, #He, Hrec⟩
    imod ghostVar_update_halves c live f f $$ Ht Ht' with ⟨Ht, Ht'⟩
    imod Hclose $$ [Hr Ht'] with -
    · inext; iunfold spBody; ileft; iexists c; iframe Ht'
      iunfold spSaved; iframe Hr; iright; iexists P, cap; iframe HP Hmem Hcap
      ipureintro; exact hcP.symm
    imodintro; iframe Hnc He Hrec
    iexists live, stop; iframe Hv Ht
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- Reopen the spender before consuming the stopped data directory. -/
theorem spSaved_bootWN (c : DataNU) (NR : Robust.WalAbs → IProp GF) (w : Robust.WalAbs) (d : DA)
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (a : GName) (f : Nat) :
    spSaved (GF := GF) γ k id a c.γr f ∗ floorRestWN c NR w d ⊢ |={⊤}=>
      floorRestWN c NR w d ∗ spLive γ k id a c.γr f ∗ spCrash γ k id a c.γr ∗ spBound γ k d f := by
  unfold floorRestWN
  iintro ⟨Hs, %cur, (#Hr | ⟨#Hr, Hnr⟩), Hg⟩
  · imod spSaved_boot γ k id a c.γr f c.γsd cur d _ $$ [$Hs $Hg $Hr] with ⟨Hg, Hv, Hc, #Hb⟩
    imodintro; iframe Hv Hc Hb; iexists cur; iframe Hg; ileft; iexact Hr
  · imod spSaved_boot γ k id a c.γr f c.γsd cur d _ $$ [$Hs $Hg $Hr] with ⟨Hg, Hv, Hc, #Hb⟩
    imodintro; iframe Hv Hc Hb; iexists cur; iframe Hg; iright; iframe Hr Hnr

/-- Transfer the row to the next generation under the old crash token. -/
theorem spCrash_move [GoLocalContext] (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    spCrash (hG := ⟨G, Robust.atCtxD L⟩) γ k id a reg ∗ crashed (hC := (Robust.atCtxD L).goose_crashGS) ⊢ |={⊤}=>
      ∃ f, spSaved (hG := ⟨G, Robust.atCtxD L'⟩) γ k id a reg f := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  exact spCrash_take (GF := GF) (hG := ⟨G, Robust.atCtxD L⟩) γ k id a reg

end Perennial.EtcdGrove
