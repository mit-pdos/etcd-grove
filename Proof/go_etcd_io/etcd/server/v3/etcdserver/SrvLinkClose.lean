/-
(d6 round (B) B2, layer C) **The apply thread's steps at the server's link** (`srvLink`), shared by the proofs of
`EtcdServer.applyEntryNormal` and `EtcdServer.apply`: an entry's close at the server's channel (`hookClose_srv`, with
`closeId_srv` and `lkStep_srvLink_doneBumped`), a skipped entry's identity row (`skip_done_srv`), the entry's target
witness `srvNxT` for the KV certificates (`srvNxT_entry`), and the apply thread's link halves lent from `srvBeOwn`
(`srvBeOwnLent_poolL`). Proof-internal; no spec, predicate or axiom text.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieChan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName}

/-- (d6 round (B) B2, layer C) **The identity row of an entry, at the published names**: with the late slot published
at the server's names (`srvLatePub`) and the committed prefix `A ++ [m]` ending at `i`, an entry whose KV model step is the
identity (`hid`) leaves the row of `i` (`idRow`): every committed prefix ending at `i` is `A ++ [m]`. -/
theorem idRow_of_pub (γw : GName) (γr : ReadNames) (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel) (i : w64)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (nm : SrvLate) :
    (srvLatePub (GF := GF) γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) ∗ latePub γw nm ⊢
      idRow γr.raft.raft nm (uint.Z i) := by
  iintro ⟨⟨#Hp, #Hlb⟩, #Hn⟩
  iunfold srvLatePub at Hp
  icases Hp with ⟨%nm', #Hn', %Hf⟩
  iunfold latePub at Hn Hn'
  icombine Hn Hn' gives %Hc
  obtain ⟨-, Hc⟩ := Hc
  cases Option.some_inj.mp Hc
  obtain ⟨-, h2, h3, h4⟩ := Hf
  have hrn : lateRN γr.raft.raft nm = γr.raft := by
    unfold lateRN; rw [h3, h4]
  iunfold idRow
  rw [hrn, h4, h2]
  iintro !> %A' #HA' %hA'
  ihave %Hpre := srvRLogLb_prefix γr.raft A' (A ++ [m]) $$ [$HA' $Hlb]
  ipureintro
  have hl : A'.length = (A ++ [m]).length := by simp only [List.length_append, List.length_singleton]; omega
  have he : A' = A ++ [m] := by
    rcases Hpre with h | h
    · exact h.eq_of_length hl
    · exact (h.eq_of_length hl.symm).symm
  subst he
  rw [List.dropLast_concat]; exact hid


/-- (2026-12-14, the physical lease-primary claim) **An entry that is not a lease-primary request leaves the claim**:
`claimStep` moves only at a `LeasePrimary`. What the non-LP closes' `hcl` comes from. -/
theorem kvClaim_snoc_nonLP (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (h : ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq ≠ .leasePrimary) :
    kvClaim γk (A ++ [m]) = kvClaim γk A := by
  rw [kvClaim_snoc]
  unfold claimStep
  by_cases hc : (m.typ = W32 0 ∧ m.data ≠ [] ∧ uint.Z γk.c0 < uint.Z m.index)
  · rw [if_pos hc]
    cases hd : apply.irrDecode m.data with
    | none => rfl
    | some rq => dsimp only; rw [if_neg (h rq hd)]
  · rw [if_neg hc]

/-- (2026-12-14) **A lease-primary entry above the start moves the claim by one**. -/
theorem kvClaim_snoc_LP (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hc0 : uint.Z γk.c0 < uint.Z m.index)
    (hdec : apply.irrDecode m.data = some rq) (hl : apply.dispatchKind rq = .leasePrimary) :
    kvClaim γk (A ++ [m]) = kvClaim γk A + W64 1 := by
  rw [kvClaim_snoc]
  unfold claimStep
  rw [if_pos ⟨ht, hd, hc0⟩, hdec]
  dsimp only
  rw [if_pos hl]

/-- (d6 round (B) B2, layer C) **An entry processed with no writes, at the server's link** (`skip_doneR` with
`lkStep_srvLink_skipId`): its identity row from `idRow_of_pub`. -/
theorem skip_done_srv (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } := by
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  iapply (skip_doneR (Rw := TRow.triv) γ s i hp hi hlt (srvLink γr.raft.raft γw)
    iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    (lkStep_srvLink_skipId γ γr.raft.raft γw _ s i hp hi'
      (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
      (by
        iintro ⟨⟨Hp, -⟩, HB⟩
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, Hp, -⟩
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB])
      (lpAdv_id γw γ.ph γr E A m (uint.Z i) hlen.symm hcl))) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb


/-- A target witness at hand, beside a chain witness (the certificates' `W l ∗ □ E.NxT l`). -/
theorem nxPair_withL (E : apply.AEnv GF) {W : mvcc.Log → IProp GF} (l : mvcc.Log) :
    □ E.NxT l ⊢ W l -∗ W l ∗ □ E.NxT l := by
  iintro #H Hw
  iframe Hw
  imodintro; iexact H


/-- `nxPair_withL` at a log equal to the witness's. -/
theorem nxPair_withEq (E : apply.AEnv GF) {W : mvcc.Log → IProp GF} (l l' : mvcc.Log) (h : l = l') :
    □ E.NxT l ⊢ W l' -∗ W l' ∗ □ E.NxT l' := by
  subst h; exact nxPair_withL E l


/-- An authority keeps itself and gives its lower bound. -/
theorem monoNat_auth_lbL (γ : GName) (q : Qp) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ q n ⊢ monoNatLbOwn γ n ∗ monoNatAuthOwn γ q n :=
  persistent_entails_right (by iintro H; iapply (monoNatLbOwn_get γ q n) $$ H)


/-- (d6 round (B) B2, layer C) **The server's link gives the counter's lower bound at `s.p`**: published (the late slot
`nm0`) and not lent (the apply thread's half of the lend flag at `false`), the link holds the counter's authority at
`s.p`. -/
theorem srvLink_lb (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (nm0 : SrvLate) :
    latePub (GF := GF) γw nm0 ∗ lendRead γw false ∗ consLk γ0 (srvLink γ γw) s ⊢
      lendRead γw false ∗ consLk γ0 (srvLink γ γw) s ∗ monoNatLbOwn nm0.γp (uint.nat s.p) := by
  iintro ⟨#Hp0, Hh, HL⟩
  iunfold consLk at HL
  icases HL with (HB | ⟨#He, HI⟩)
  · iexfalso; icases HB with ⟨HB, -⟩; iapply srvLink_B_pub γ γw nm0 $$ [$Hp0 $HB]
  rw [srvLink_IL]
  iunfold lendRead at Hh
  icases Hh with ⟨%nm', #Hp', Hh⟩
  icases HI with ⟨%nm, #Hp, HL⟩
  iunfold latePub at Hp Hp' Hp0
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icombine Hp Hp0 gives %Hn0
  obtain ⟨-, Hn0⟩ := Hn0
  have Hn0' := Option.some_inj.mp Hn0
  subst nm0
  icases HL with (⟨HL, Hf, Hsl⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨-, Ht⟩
    iexfalso
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  iunfold ixLinkAt at HL
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  icases monoNat_auth_lbL nm.γp 1 (uint.nat s.p) $$ Hc with ⟨#Hl, Hc⟩
  iframe Hl
  isplitl [Hh]
  · iunfold lendRead; iexists nm; iunfold latePub; iframe Hp Hh
  iunfold consLk
  iright
  iframe He
  rw [srvLink_IL]
  iexists nm
  iunfold latePub
  iframe Hp
  ileft
  iframe Hf Hsl
  iunfold ixLinkAt
  iexists pd, A
  iframe Hm Hlb Hc Hr Hb
  ipureintro; exact Hok


/-- I-L. Read the next prefix through a link which also carries other writer resources.
The lower bound is observed without consuming either half of the link. -/
theorem srvNxT_entry_at (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) (Lk : TLink GF)
    (hread : ∀ nm : SrvLate, latePub γw nm ∗ lendRead γw false ∗ consLk γ Lk st ⊢
      lendRead γw false ∗ consLk γ Lk st ∗ monoNatLbOwn nm.γp (uint.nat st.p)) :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendRead γw false -∗ applyThread γ st ={⊤}=∗
      lendRead γw false ∗ applyThread γ st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  have hn : uint.nat γr.raft.ai0 + (A ++ [m]).length - 1 = uint.nat st.p := by
    have hZ : uint.Z st.p = uint.Z γr.raft.ai0 + A.length := by rw [hi] at hlt hlen; word
    have e1 : ((uint.nat γr.raft.ai0 : Nat) : Int) = uint.Z γr.raft.ai0 := by word
    have e2 : ((uint.nat st.p : Nat) : Int) = uint.Z st.p := by word
    simp only [List.length_append, List.length_singleton]; omega
  iintro #Hinv #Hp #Hlb Hlh Hst
  iunfold srvLatePub at Hp
  icases Hp with ⟨%nm, #Hn, %Hf⟩
  obtain ⟨-, h2, h3, h4⟩ := Hf
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  icases hread nm $$ [$Hn $Hlh $HL] with ⟨Hlh, HL, #Hlbp⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l st st mi w (Int.le_refl _) st.eff st.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iframe Hlh
  isplitl [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  iunfold srvNxT
  iexists nm, A ++ [m]
  iframe Hn
  rw [h2, h3, h4, hn]
  iframe Hlb Hlbp
  ipureintro; rfl

/-- (d6 round (B) B2, layer C) **The entry's target witness** (`srvNxT`, the server's `E.NxT`, which the KV certificates
take): the committed prefix `A ++ [m]` through the next entry `m = st.p + 1`, at the published names, with the counter's
lower bound at `st.p` read off the link in the protocol invariant (the apply thread's half at `st`, the lend flag's at
`false`). -/
theorem srvNxT_entry (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendRead γw false -∗ applyThread γ st ={⊤}=∗
      lendRead γw false ∗ applyThread γ st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  exact srvNxT_entry_at γ st γr γw E A m hlen hi hlt (srvLink γr.raft.raft γw)
    (srvLink_lb γ γr.raft.raft γw st)

/-- (d6 round (B) B2, layer C) **The close's identity resource at the published names** (`lkStep_srvLink_closeId`'s
`R`): the committed prefix `A ++ [m]` ending at `i`, read at the late slot's names, with its identity row. -/
theorem closeIdR_of_pub (γw : GName) (γr : ReadNames) (E : apply.AEnv GF) (A : List EntryModel) (m : EntryModel)
    (i : w64) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (nm : SrvLate) :
    (srvLatePub (GF := GF) γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) ∗ latePub γw nm ⊢
      ∃ Ak : List EntryModel, srvRLogLb (lateRN γr.raft.raft nm) Ak ∗ idRow γr.raft.raft nm (uint.Z i) ∗
        ⌜uint.Z nm.ai0 + Ak.length = uint.Z i⌝ := by
  iintro ⟨⟨#Hp, #Hlb⟩, #Hn⟩
  ihave #Hrow : idRow (GF := GF) γr.raft.raft nm (uint.Z i) $$ []
  · iapply idRow_of_pub γw γr E A m i hlen hid nm
    iframe Hp Hlb Hn
  iunfold srvLatePub at Hp
  icases Hp with ⟨%nm', #Hn', %Hf⟩
  iunfold latePub at Hn Hn'
  icombine Hn Hn' gives %Hc
  obtain ⟨-, Hc⟩ := Hc
  cases Option.some_inj.mp Hc
  obtain ⟨-, h2, h3, h4⟩ := Hf
  have hrn : lateRN γr.raft.raft nm = γr.raft := by
    unfold lateRN; rw [h3, h4]
  iexists A ++ [m]
  rw [hrn]
  iframe Hlb Hrow
  ipureintro
  rw [h4]; simp only [List.length_append, List.length_singleton]; omega


/-- (d6 round (B) B2, layer C) **The close of an entry whose KV step is the identity, at the server's link**
(`writes_doneR` with `lkStep_srvLink_closeId`): the unbumped witness kept. -/
theorem closeId_srv (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗ applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  iintro #Hinv #Hp #Hlb Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneR (Rw := TRow.triv) γ s hp (srvLink γr.raft.raft γw)
    iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) iprop(unbumpWit γw)
    (lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl))) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb


/-- (2026-12-14, #92 7705547907) **The lease-primary put, at the server's link**: with the entry `m` in flight after the
processed prefix `A` (whose claim is `cl`), the batch lock's `½` and the thread's `⅜` of the claim-key ghost at `cl`
join the link's claim slot `⅛` (at `A`'s claim: the slot cannot already be at `A ++ [m]`, whose claim is `cl + 1`);
the whole moves to `cl + 1`, and the slot to `A ++ [m]` (its pending case). -/
theorem srvLink_lpPut (γ0 : ApplyNames) (γw : GName) (γr : ReadNames) (E : apply.AEnv GF) (s : ApplyState)
    (A : List EntryModel) (m : EntryModel) (cl : w64) (hp : s.pending = true)
    (hpA : uint.Z γr.raft.ai0 + A.length = uint.Z s.p)
    (hcS : kvClaim γr.kv (A ++ [m]) = cl + W64 1) (hnw : cl + W64 1 ≠ cl) :
    srvLatePub (GF := GF) γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ lendRead γw false ∗
      dghostVar γ0.ph.ck (DFrac.own (1 : Qp).half) cl ∗ dghostVar γ0.ph.ck (DFrac.own apply.claimFrac38) cl ∗
      consLk γ0 (srvLink γr.raft.raft γw) s ⊢
    |==> (lendRead (GF := GF) γw false ∗ dghostVar γ0.ph.ck (DFrac.own (1 : Qp).half) (cl + W64 1) ∗
      dghostVar γ0.ph.ck (DFrac.own apply.claimFrac38) (cl + W64 1) ∗ consLk γ0 (srvLink γr.raft.raft γw) s) := by
  iintro ⟨#Hl, #HAm, Hh, H1, H2, HL⟩
  iunfold lendRead at Hh
  icases Hh with ⟨%nm', #Hp', Hh⟩
  iunfold consLk at HL
  icases HL with (⟨HB, -⟩ | ⟨#He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft γw nm' $$ [$Hp' $HB]
  rw [srvLink_IL]
  icases HI with ⟨%nm, #Hp, HL⟩
  ihave #Hpc := Hp
  iunfold latePub at Hpc Hp'
  icombine Hpc Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨HL, Hf, Hs⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨-, Ht⟩
    iexfalso
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  iunfold lpSlotN at Hs
  icases Hs with ⟨%D, %v, #HD, Hv, %hv⟩
  ihave %hn := srvLatePub_nm γw γr E nm $$ [$Hl $Hp]
  obtain ⟨hrn, hk⟩ := hn
  have hai : nm.ai0 = γr.raft.ai0 := by rw [← hrn]
  ihave #HD' : srvRLogLb γr.raft D $$ [HD]
  · rw [← hrn]; iexact HD
  icases srvRLogLb_prefix γr.raft D (A ++ [m]) $$ [HD' HAm] with %hc
  · iframe HD' HAm
  ihave %e := dghostVar_agree _ _ _ _ _ $$ H2 Hv
  have hv1 : v = kvClaim γr.kv D := by rw [← hk]; exact hv.1
  have hDA : D = A := by
    rcases hv.2 with hl | ⟨-, hl⟩
    · exact prefix_snoc_len hc (by rw [hai] at hl; omega)
    · exfalso
      have hD : D = A ++ [m] := by
        rcases hc with hc | hc
        · exact hc.eq_of_length (by rw [hai] at hl; simp; omega)
        · exact (hc.eq_of_length (by rw [hai] at hl; simp; omega)).symm
      apply hnw
      rw [← hcS, ← hD, ← hv1, ← e]
  ihave Hv : dghostVar γ0.ph.ck (DFrac.own (1 : Qp).half.half.half) cl $$ [Hv]
  · rw [e]; iexact Hv
  imod apply.ck_bump γ0.ph.ck cl (cl + W64 1) $$ [H1 H2 Hv] with ⟨H1, H2, Hv⟩
  · iframe H1 H2 Hv
  imodintro
  isplitl [Hh]
  · iunfold lendRead; iexists nm; iframe Hp Hh
  iframe H1 H2
  iunfold consLk
  iright
  iframe He
  rw [srvLink_IL]
  iexists nm
  iframe Hp
  ileft
  iframe HL Hf
  iunfold lpSlotN
  iexists (A ++ [m]), (cl + W64 1)
  iframe Hv
  isplitr
  · rw [hrn]; iexact HAm
  ipureintro
  refine ⟨by rw [hk, hcS], Or.inr ⟨hp, ?_⟩⟩
  rw [hai]; simp only [List.length_append, List.length_singleton]; push_cast; omega

/-- (d6 round (B) B2, layer C) **The hook's output, closed at the server's channel** (`srvApi.srvChan`): the input is
the apply thread's state with the entry in flight and the unbumped witness; given back with no commit, or after a commit
of nothing, the entry's KV step is the identity (`hid`, from the outcome fact at the log kept) and the close re-links
(`closeId_srv`); after a commit with the bump witness, `lkStep_srvLink_doneBumped`. The batch lock's invariant from
the hook's `hookDone` and the protocol's token. -/
theorem hookClose_srv (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    -- (2026-12-14) the entry is not a lease-primary one: it leaves the claim
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThread γ { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro #Hinv #Hp #Hlb ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm, Hmt, HTM, #Hreg⟩
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists ({ st with k := m.index, pending := true } : ApplyState)
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu
  iintro Hc
  ihave Hfin : iprop(|={⊤}=> applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw)
    $$ [Hc Hcu]
  · icases Hc with (⟨⟨Hst, -, Hu⟩, %Hok⟩ | ⟨%pend, ⟨Hst, Hw⟩, %Hok⟩)
    · iapply (closeId_srv γ _ γr γw E A m rfl hk hlen' (hid Hok) hcl) $$ Hinv Hp Hlb Hu [Hst Hcu]
      iunfold applyThread; iframe Hst Hcu
    icases Hw with (⟨%hpd, Hu⟩ | Hw)
    · subst hpd
      have Hok' : apply.closeOk c rq log lg T X log := by
        simpa only [mvcc.commitLog, ↓reduceIte] using Hok
      iapply (closeId_srv γ _ γr γw E A m rfl hk hlen' (hid Hok') hcl) $$ Hinv Hp Hlb Hu [Hst Hcu]
      iunfold applyThread; iframe Hst Hcu
    ihave #Ht : iprop(□ (True : IProp GF)) $$ []
    · imodintro; itrivial
    ihave Hfin2 : iprop(|={⊤}=> applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗
        (unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))) $$ [Hw Hst Hcu]
    · iapply (writes_doneR (Rw := TRow.triv) γ _ rfl (srvLink γr.raft.raft γw)
        iprop(bumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))
        iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))
        (lkStep_srvLink_doneBumped γ γr.raft.raft γw _ hk rfl _
          (lpAdv_id γw γ.ph γr E A m _ hlen'.symm hcl))) $$ Hinv Ht [Hw] [Hst Hcu]
      · iframe Hw Hp Hlb
      iunfold applyThread; iframe Hst Hcu
    imod Hfin2 with ⟨Hst, Htok, Hu, -⟩
    imodintro; iframe Hst Htok Hu
  imod Hfin with ⟨Hst, Htok, Hu⟩
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg


/-- The `v3` post with its no-lock fact. -/
theorem cPost_true_cases (Pre Post : IProp GF) (φ : Prop) :
    apply.cPost true Pre Post φ ⊢ Post ∨ (Pre ∗ ⌜φ⌝) := by
  simp only [apply.cPost, ↓reduceIte]
  iintro H; iexact H


/-- (d6 round (B) B2, layer C) **The apply thread's backend facts, pool and link halves, lent from its part of
`s.be`** (`srvBeOwn_pool` with `srvBeOwn`'s last two conjuncts, the lend flag's half and the unbumped witness, which
the hook's triple and the close take). -/
theorem srvBeOwnLent_poolL (s : Loc) (E : apply.AEnv GF) :
    srvBeOwnLent (GF := GF) s E lw ⊢ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeRO d ∗
      backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ lendRead lw false ∗ unbumpWit lw ∗
      (backend.bkRPool d.γB d.P d.be -∗ apply.bkRT d -∗ lendRead lw false -∗ unbumpWit lw -∗
        srvBeOwnLent s E lw) := by
  iintro H
  iunfold srvBeOwnLent at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, Hlh, Hub⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hro Hpl Hrt Hlh Hub
  iintro Hpl Hrt Hlh Hub
  iunfold srvBeOwnLent
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlh Hub
  ipureintro; exact Hd


/-- (d6 round (B) B2, gap (ii)) **`srvLink_lend` with the unbumped witness in place of `s.pending = false`**: the apply
thread's γu token (`unbumpWit`, given back) refutes the link's bumped arm, so the link holds the bump witness's token,
which goes into `lentOut`. What the snapshot's swap takes (`applySnapshot` does not know the state's `pending`). -/
theorem srvLink_lendCore (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (π' : ApplyPhys) (s s' : ApplyState)
    (hps' : s'.pending = false) :
    lendHalf (GF := GF) γw false ∗ unbumpWit γw ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (unbumpWit γw ∗ consLk (γ0.withPh π') (srvLink γ γw) s' ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut γw nm (uint.nat s.p) ∗
        -- (2026-12-14) the OLD backend's claim slot, given back
        lpSlotN γ nm γ0.ph s) := by
  iintro ⟨Hh, Hu, HL⟩
  iunfold lendHalf at Hh
  icases Hh with ⟨%nm, #Hp, Hh⟩
  iunfold unbumpWit at Hu
  icases Hu with ⟨%nmu, #Hpu, Hu⟩
  iunfold consLk at HL
  icases HL with (HB | ⟨#He, HI⟩)
  · iexfalso; icases HB with ⟨HB, -⟩; iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  rw [srvLink_IL] at *
  icases HI with ⟨%nm', #Hp', HL⟩
  iunfold latePub at Hp Hp' Hpu
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icombine Hp Hpu gives %Hnu
  obtain ⟨-, Hnu⟩ := Hnu
  have Hnu' := Option.some_inj.mp Hnu
  subst nmu
  icases HL with (⟨HL, Hf, Hsl⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨-, Ht⟩
    iexfalso
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  iunfold ixLinkAt at HL
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  icases Hb with (⟨%Hb, Hu'⟩ | ⟨-, Hb⟩)
  · iexfalso; iapply (token_exclusive (GF := GF) nm.γu) $$ Hu Hu'
  imod ghostVar_update_halves true nm.γlend false false $$ Hh Hf with ⟨Hh, Hf⟩
  imodintro
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iunfold latePub; iframe Hp Hu
  isplitl [Hf]
  · iunfold consLk
    iright
    isplitr
    · iapply bootEnded_toPh γ0 π' $$ He
    rw [srvLink_IL]
    iexists nm
    iunfold latePub
    iframe Hp
    iright
    iunfold lentAt
    iframe Hf
    ipureintro; exact hps'
  iexists nm, (kvModel nm.γk A, pd)
  iframe Hm Hsl
  iunfold lentOut
  iunfold latePub
  iframe Hp Hc Hb Hh

/-- I-L. The plain link has no writer counter. The server operation
can leave the new counter half to a combined writer instead. -/
theorem srvLink_lendU (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (π' : ApplyPhys) (s s' : ApplyState)
    (hps' : s'.pending = false) :
    lendHalf (GF := GF) γw false ∗ unbumpWit γw ∗ lsOwn π' ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (unbumpWit γw ∗ consLk (γ0.withPh π') (srvLink γ γw) s' ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut γw nm (uint.nat s.p) ∗ lpSlotN γ nm γ0.ph s) := by
  iintro ⟨Hh, Hu, -, HL⟩
  iapply srvLink_lendCore γ0 γ γw π' s s' hps' $$ [$Hh $Hu $HL]

/-- The identity rows read only the late slot's KV names, log start and raft names: two slots agreeing on those have the
same rows. -/
theorem idRows_congr (γ : SrvRaft) (nm nm' : SrvLate) (eff p : Int) (hk : nm'.γk = nm.γk) (hpre : nm'.pre = nm.pre)
    (hai : nm'.ai0 = nm.ai0) : idRows (GF := GF) γ nm' eff p = idRows γ nm eff p := by
  unfold idRows idRow lateRN; rw [hk, hpre, hai]

/-- (d6 round (B) B2, part 1) **The server publishes its late slot** (`NewServer`, `NewServerR`, before the apply thread
starts): with the protocol invariant at the server's link, the slot's other half at `none`, the apply thread's half at `s`
(so the invariant is at `s`, not frozen), the boot ended, the mirror's eighth at the KV model of a committed prefix `A` whose
end is in `[s.eff, s.p]`, with the identity rows of `(s.eff, s.p]`, the late names `nm0`'s KV, log and mirror names are
published, with fresh counter, bump, lend and unbumped names: the link goes to its live part at them, and the apply thread
gets its lend half at `false` and the unbumped witness. -/
theorem srvLink_publish_at (γA : ApplyNames) (Rw : TRow GF) (γ : SrvRaft) (γw : GName) (nm0 : SrvLate)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hA : uint.Z s.eff ≤ uint.Z nm0.ai0 + A.length ∧ uint.Z nm0.ai0 + A.length ≤ uint.Z s.p)
    -- (2026-12-14) the claim slot's first value: the claim of a committed prefix `D` ending at `p`
    (D : List EntryModel) (hD : uint.Z nm0.ai0 + D.length = uint.Z s.p) :
    inv applyN (consInv (GF := GF) γA Rw (srvLink γ γw)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA s ∗ bootEnded γA ∗
      ghostVar nm0.γs.st (1 : Qp).half.half.half (kvModel nm0.γk A, pd) ∗ srvRLogLb (lateRN γ nm0) A ∗
      idRows γ nm0 (uint.Z s.eff) (uint.Z s.p) ∗
      srvRLogLb (lateRN γ nm0) D ∗ dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim nm0.γk D) ⊢
      |={⊤}=> ∃ nm : SrvLate, latePub γw nm ∗
        ⌜nm.γs = nm0.γs ∧ nm.γk = nm0.γk ∧ nm.pre = nm0.pre ∧ nm.ai0 = nm0.ai0⌝ ∗
        lendHalf γw false ∗ unbumpWit γw ∗ applyThread γA s := by
  iintro ⟨#Hinv, Hw, Hst, #He, Hm, #Hlb, #Hr, #HD, Hck⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat s.p)) with ⟨%γp, Hc, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γb, Hb⟩
  imod (token_alloc (GF := GF)) with ⟨%γu, Hu⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γl, Hl⟩
  ihave ⟨Hl1, Hl2⟩ := (ghostVar_split_half γl (1 : Qp) false).1 $$ Hl
  let nm : SrvLate := ⟨nm0.γs, nm0.γk, nm0.pre, nm0.ai0, γp, γb, γl, γu⟩
  have hR : idRows (GF := GF) γ nm (uint.Z s.eff) (uint.Z s.p) = idRows γ nm0 (uint.Z s.eff) (uint.Z s.p) :=
    idRows_congr γ nm0 nm _ _ rfl rfl rfl
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := srvLink γ γw) γA $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hrst, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  ihave Hix : ixLinkAt (GF := GF) γ nm s $$ [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A
    iframe Hm Hlb Hc
    isplitr
    · ipureintro; left; exact hA
    isplitr
    · rw [hR]; iexact Hr
    iright
    iframe Hb
    ipureintro; exact hA.2
  ihave Hsl := lpSlotN_intro γ nm γA.ph s D hD $$ [$HD $Hck]
  imod (srvLink_publish _ γA γ γw nm s) $$ [$Hw $HL $He $Hix $Hl1 $Hsl] with ⟨HL, #Hp⟩
  imod Hclose $$ [Hci Hrst HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := srvLink γ γw) γA l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hrst Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iexists nm
  iframe Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hl2]
  · iunfold lendHalf; iexists nm; iframe Hp Hl2
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iframe Hp Hu
  iunfold applyThread; iframe Hst Hcu

/-- I-L. An unpublished late slot rules out the live server component. -/
theorem srvLink_unpublished (γ : SrvRaft) (γw : GName) (π : ApplyPhys) (s : ApplyState) :
    dghostVar (GF := GF) γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (srvLink γ γw).IL π s ⊢ False := by
  iintro ⟨Hw, HI⟩
  try rw [srvLink_IL] at *
  icases HI with ⟨%nm, Hp, -⟩
  iunfold latePub at Hp
  icombine Hw Hp gives %Hc
  obtain ⟨-, h⟩ := Hc
  exact absurd h (by simp)

/-- (d6 round (B) B2, part 1, a restart) **Before the publication the apply thread raises the protocol's `eff`** to any `e`
up to the stored index (`stOk` allows it, nothing is in flight): the link is still in its boot part (the slot's other half at
`none` refutes the live part), which no state names. What lets a restart, whose boot leaves `eff = 0 < p`, publish at
`eff = p` with no identity row. -/
theorem srvLink_effRaise_at (γA : ApplyNames) (γw : GName) (Lk : TLink GF)
    (hpre : ∀ π t, dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ Lk.IL π t ⊢ False)
    (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA { s with eff := e } := by
  iintro ⟨#Hinv, Hw, Hst⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γA $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hwr, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  -- the link: in its boot part (the published part is refuted by the slot's half at `none`)
  ihave HL : consLk (GF := GF) γA Lk { s with eff := e } ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) $$ [HL Hw]
  · iunfold consLk at HL
    icases HL with (HB | ⟨-, HI⟩)
    · iframe Hw
      iunfold consLk
      ileft
      iexact HB
    · iexfalso
      iapply hpre γA.ph s $$ [$Hw $HI]
  icases HL with ⟨HL, Hw⟩
  imod ghostVar_update_halves { s with eff := e } $$ Hst Hs with ⟨Hst, Hs⟩
  ihave #Hir' : iprop(□ (TRow.triv (GF := GF)).IR e s.p) $$ []
  · imodintro; itrivial
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hwr Hfzt Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γA l s ({ s with eff := e }) mi w (Int.le_refl _) e s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt Hhc
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    refine ⟨Hmk, Hk0, Hw0, ?_, Hwm⟩
    unfold stOk at Hok ⊢
    dsimp only
    omega
  imodintro
  iframe Hw
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- I-L. Pre-publication raise at the ordinary server link. -/
theorem srvLink_effRaise (γA : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (srvLink γ γw)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA { s with eff := e } := by
  exact srvLink_effRaise_at γA γw (srvLink γ γw) (srvLink_unpublished γ γw) s e hp he

/-- `srvLink_publish_at` at any fraction `q` of `γA.cur` (agreement only, never mutates `γA.cur`). -/
theorem srvLink_publish_atQ (γA : ApplyNames) (q : Qp) (Rw : TRow GF) (γ : SrvRaft) (γw : GName) (nm0 : SrvLate)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hA : uint.Z s.eff ≤ uint.Z nm0.ai0 + A.length ∧ uint.Z nm0.ai0 + A.length ≤ uint.Z s.p)
    -- (2026-12-14) the claim slot's first value: the claim of a committed prefix `D` ending at `p`
    (D : List EntryModel) (hD : uint.Z nm0.ai0 + D.length = uint.Z s.p) :
    inv applyN (consInv (GF := GF) γA Rw (srvLink γ γw)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      ghostVar nm0.γs.st (1 : Qp).half.half.half (kvModel nm0.γk A, pd) ∗ srvRLogLb (lateRN γ nm0) A ∗
      idRows γ nm0 (uint.Z s.eff) (uint.Z s.p) ∗
      srvRLogLb (lateRN γ nm0) D ∗ dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim nm0.γk D) ⊢
      |={⊤}=> ∃ nm : SrvLate, latePub γw nm ∗
        ⌜nm.γs = nm0.γs ∧ nm.γk = nm0.γk ∧ nm.pre = nm0.pre ∧ nm.ai0 = nm0.ai0⌝ ∗
        lendHalf γw false ∗ unbumpWit γw ∗ applyThreadQ γA q s := by
  iintro ⟨#Hinv, Hw, Hst, #He, Hm, #Hlb, #Hr, #HD, Hck⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat s.p)) with ⟨%γp, Hc, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γb, Hb⟩
  imod (token_alloc (GF := GF)) with ⟨%γu, Hu⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γl, Hl⟩
  ihave ⟨Hl1, Hl2⟩ := (ghostVar_split_half γl (1 : Qp) false).1 $$ Hl
  let nm : SrvLate := ⟨nm0.γs, nm0.γk, nm0.pre, nm0.ai0, γp, γb, γl, γu⟩
  have hR : idRows (GF := GF) γ nm (uint.Z s.eff) (uint.Z s.p) = idRows γ nm0 (uint.Z s.eff) (uint.Z s.p) :=
    idRows_congr γ nm0 nm _ _ rfl rfl rfl
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := srvLink γ γw) γA q $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hrst, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  ihave Hix : ixLinkAt (GF := GF) γ nm s $$ [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A
    iframe Hm Hlb Hc
    isplitr
    · ipureintro; left; exact hA
    isplitr
    · rw [hR]; iexact Hr
    iright
    iframe Hb
    ipureintro; exact hA.2
  ihave Hsl := lpSlotN_intro γ nm γA.ph s D hD $$ [$HD $Hck]
  imod (srvLink_publish _ γA γ γw nm s) $$ [$Hw $HL $He $Hix $Hl1 $Hsl] with ⟨HL, #Hp⟩
  imod Hclose $$ [Hci Hrst HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := srvLink γ γw) γA l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hrst Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iexists nm
  iframe Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hl2]
  · iunfold lendHalf; iexists nm; iframe Hp Hl2
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iframe Hp Hu
  iunfold applyThreadQ; iframe Hst Hcu

/-- Both shares are read only. The caller keeps its entire unpublished share. -/
theorem srvLink_effRaise_atShares (γA : ApplyNames) (q qw : Qp) (γw : GName) (Lk : TLink GF)
    (hpre : ∀ π t, dghostVar γw (DFrac.own qw) (none : Option SrvLate) ∗ Lk.IL π t ⊢ False)
    (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗
      dghostVar γw (DFrac.own qw) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own qw) (none : Option SrvLate) ∗ applyThreadQ γA q { s with eff := e } := by
  iintro ⟨#Hinv, Hw, Hst⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γA q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hwr, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  ihave HL : consLk (GF := GF) γA Lk { s with eff := e } ∗
      dghostVar γw (DFrac.own qw) (none : Option SrvLate) $$ [HL Hw]
  · iunfold consLk at HL
    icases HL with (HB | ⟨-, HI⟩)
    · iframe Hw; iunfold consLk; ileft; iexact HB
    · iexfalso; iapply hpre γA.ph s $$ [$Hw $HI]
  icases HL with ⟨HL, Hw⟩
  imod ghostVar_update_halves { s with eff := e } $$ Hst Hs with ⟨Hst, Hs⟩
  ihave #Hir' : iprop(□ (TRow.triv (GF := GF)).IR e s.p) $$ []
  · imodintro; itrivial
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hwr Hfzt Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γA l s ({ s with eff := e }) mi w (Int.le_refl _) e s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]; · iexact HL
    ileft; iunfold consInvAt; iframe Hfzt Hhc; iframe
    iunfold flightInv; dsimp only; (try rw [hp])
    ipureintro
    refine ⟨Hmk, Hk0, Hw0, ?_, Hwm⟩
    unfold stOk at Hok ⊢; dsimp only; omega
  imodintro
  iframe Hw
  iunfold applyThreadQ; iframe Hcu; (try rw [hp]); iexact Hst

/-- `srvLink_effRaise_at` at any fraction `q` of `γA.cur` (agreement only, never mutates `γA.cur`). -/
theorem srvLink_effRaise_atQ (γA : ApplyNames) (q : Qp) (γw : GName) (Lk : TLink GF)
    (hpre : ∀ π t, dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ Lk.IL π t ⊢ False)
    (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q { s with eff := e } :=
  srvLink_effRaise_atShares γA q (1 : Qp).half γw Lk hpre s e hp he

/-- `srvLink_effRaise` at any fraction `q` of `γA.cur`. -/
theorem srvLink_effRaiseQ (γA : ApplyNames) (q : Qp) (γ : SrvRaft) (γw : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (srvLink γ γw)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q { s with eff := e } := by
  exact srvLink_effRaise_atQ γA q γw (srvLink γ γw) (srvLink_unpublished γ γw) s e hp he

/-- The consistent index's load supply reads only the state's `k`: it holds at any `eff`. -/
theorem ciLoadSup_eff (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (e : w64) :
    ciLoadSup (GF := GF) cl γ st ⊢ ciLoadSup cl γ { st with eff := e } := by
  iunfold ciLoadSup
  iintro (%h | #H)
  · ileft; ipureintro
    unfold stLoaded at h ⊢
    cases st
    split at h <;> split <;> simp_all
  · iright; iexact H

end proof

end EtcdGrove
end Perennial
