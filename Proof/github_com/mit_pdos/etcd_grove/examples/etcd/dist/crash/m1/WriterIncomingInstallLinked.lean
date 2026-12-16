/- I-S, I-L. Install the backend using the receipt from incomingOpenReady.
The metadata half goes into apply, the reset thread into the incoming
invariant and the old MVCC share back to Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingSwapLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingReadyLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSwapOpenedLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- Extract both quarters at SetBackend. Once the incoming timer is live,
only one quarter is needed to swap the physical backend pointer. -/
theorem incomingLend (s : Loc) (E : apply.AEnv GF) (lw : GName) :
    srvBeOwnLentFull (GF := GF) s E lw ⊢ lendHalf lw false ∗ unbumpWit lw ∗
      (lendRead lw false -∗ unbumpWit lw -∗ srvBeOwnLent s E lw) := by
  iintro H
  iunfold srvBeOwnLentFull at H
  icases H with ⟨%d,%Hd,Hbe,Hg,#Hro,Hpl,Hrt,Hlv,#Hsh,Hlh,Hub⟩
  iframe Hlh Hub
  iintro Hread Hub
  iunfold srvBeOwnLent
  iexists d; iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hread Hub
  ipureintro; exact Hd

theorem wp_ci_swapIncomingWith [HasExt reflectExt] (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π : ApplyPhys) (γB : BNames) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh (futPhys π γB)) s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π.m0.1)
    (srv : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (htie : E.BkTie = srvBkTie d)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) (n : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0)
    (h0 : γr.raft.ai0 = W64 0) (he : s'.eff = s'.p) (hp : s'.p = π.m0.1)
    (p ρ0 ρ : GName) (Tk R : IProp GF)
    (path : GoString) (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0)
    (Back : IProp GF) (hlend : srvBeOwnLentFull srv E lw ⊢ lendHalf lw false ∗ unbumpWit lw ∗ Back) :
    let M := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN
    let π' := futPhys π γB
    let newBk := { n with γB := γB }
    let q := (1 : Qp).half.half
    let Lk := crLink γr lw k0 γil
    let opened := openOutMH path γB P W Pk Pkh false Qo i bm Pr Hk;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        incomingTicket γ π n D E.γs γr lw s' E.γ ρ γB ∗
        dghostVar π.ck (DFrac.own q.half) (claimOfP n.P D) ∗
        ghostVar γB.view q (sData n.P D) ∗ ghostVar γB.dls q (∅ : VData) ∗
        ghostVar γB.fkd q (fkVals D) ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        srvLatePub lw γr E ∗ lastWriteHalf π'.q π'.m0.1 ∗
        (SnapshotRow.guarded p hSnap).be srv E lw ∗ ghostVar p (1 : Qp).half ρ0 ∗
        opened ∗ applyThreadQ γ (1 : Qp).half.half s ∗
        (opened -∗ applyThreadQ γ (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, M}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half π' ={M, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (ghostVar γ.cur q π' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R ∗ ghostVar p (1 : Qp).half ρ ∗
        inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
        Back ∗
        crSwapOut γr lw E γ.ph s ∗
        (∃ (A : List EntryModel) (u : Bool) (g : GName), srvRLogLb γr.raft A ∗
          ⌜uint.nat (metaIdx D) = A.length ∧ imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
            claimOfP n.P D = kvClaim γr.kv A⌝ ∗ mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗
          incomingState incomingN g (incomingShares γ π newBk D E.γs γr A lw s')
            (incomingPermission E.γ newBk ρ) ∗ ghostVar g (1 : Qp).half IncomingPhase.installed) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  intro M π' newBk q Lk opened
  iintro %Φ ⟨#Hpkg, #Hci, #Hi, #Hend, Hown, Hrt, Hticket, Hck, Hv, Hd, Hf, Hls, Htc, #Hidx,
    #Hpub, Hin, Hbo, Hp, Ho, Hst, Hinstall⟩ HΦ
  imod SnapshotRow.retireOpened p ρ0 ρ hSnap srv E lw d htie path γB P W Pk Pkh Qo i bm Pr Hk hbm hret
    $$ [$Hbo $Hp $Ho] with ⟨Hbo, #Hsh, Hq, Hpin, Hnext, Ho⟩
  icases hlend $$ Hbo with ⟨Hlh, Hub, Hback⟩
  iunfold incomingTicket at Hticket
  icases Hticket with ⟨%A,%u,%g,#HA,%himg,#Hmv,Hstate,Hg⟩
  iunfold incomingState at Hstate
  ihave #Hstate := Hstate
  have hA : uint.Z s'.p = uint.Z γr.raft.ai0 + A.length := by
    rw [hp, ← metaIdx_of_metaIs hm, h0]
    have hn := himg.1
    have := uint_nat_eq (metaIdx D)
    change uint.Z (metaIdx D) = 0 + (A.length : Int)
    omega
  obtain ⟨hN,hF⟩ := incomingSwap_masks
  have hsub : M ∖ ↑incomingN ⊆ M := fun _ hx => (Iris.Std.LawfulSet.mem_diff.1 hx).1
  iapply wp_ci_swapPinnedParked hSBNC CP γ ci s s' π' j γc b be rt hk' hps' hok hle Lk
    (crSwapOut γr lw E γ.ph s) p ρ0 ρ Tk R (M ∖ ↑incomingN) hsub hF
    (ghostVar g (1 : Qp).half IncomingPhase.installed)
    $$ [Hown Hrt Hg Hck Hv Hd Hf Hls Htc Hpin Ho Hst Hinstall Hlh Hub Hin] [Hnext Hq Hback HΦ]
  · iframe Hpkg Hci Hi Hend Hown Hrt Hls Htc Hidx Hpin
    isplitl [Hg Hck Hv Hd Hf]
    · ihave Hpark := incomingSwapPark incomingN M hN g γ π newBk D E.γs γr A lw s' E.γ ρ
        $$ [Hg Hck Hv Hd Hf]
      · isplitr; · iExactEq Hstate; rfl
        iframe Hg
        isplitl [Hck]; · iExactEq Hck; rfl
        isplitl [Hv]; · iExactEq Hv; rfl
        isplitl [Hd]; · iExactEq Hd; rfl
        iExactEq Hf; rfl
      iExactEq Hpark; rfl
    isplitl [Hlh Hub Hin]
    · iintro Hls HL
      iapply crSwapRight γ γr lw k0 γil E π' s s' A h0 hps' he hp hA
        $$ [$Hpub $Hlh $Hub $Hls $Hin $HA $HL]
    iapply Hinstall $$ Ho Hst
  iintro ⟨Hst, Hg, #Hreg, Hfs, HX, Hown, Hrt, Htk, HR⟩
  iapply HΦ
  iframe Hreg Hfs Hown Hrt Htk HR Hnext Hsh Hq Hback HX
  isplitl [Hst]; · iExactEq Hst; rfl
  iexists A,u,g; iframe HA Hmv Hg
  isplitr; · ipureintro; exact himg
  iExactEq Hstate; rfl

theorem wp_ci_swapIncoming [HasExt reflectExt] (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π : ApplyPhys) (γB : BNames) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh (futPhys π γB)) s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π.m0.1)
    (srv : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (htie : E.BkTie = srvBkTie d)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) (n : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0)
    (h0 : γr.raft.ai0 = W64 0) (he : s'.eff = s'.p) (hp : s'.p = π.m0.1)
    (p ρ0 ρ : GName) (Tk R : IProp GF)
    (path : GoString) (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0) :
    let M := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN
    let π' := futPhys π γB
    let newBk := { n with γB := γB }
    let q := (1 : Qp).half.half
    let Lk := crLink γr lw k0 γil
    let opened := openOutMH path γB P W Pk Pkh false Qo i bm Pr Hk;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        incomingTicket γ π n D E.γs γr lw s' E.γ ρ γB ∗
        dghostVar π.ck (DFrac.own q.half) (claimOfP n.P D) ∗
        ghostVar γB.view q (sData n.P D) ∗ ghostVar γB.dls q (∅ : VData) ∗
        ghostVar γB.fkd q (fkVals D) ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        srvLatePub lw γr E ∗ lastWriteHalf π'.q π'.m0.1 ∗
        (SnapshotRow.guarded p hSnap).be srv E lw ∗ ghostVar p (1 : Qp).half ρ0 ∗
        opened ∗ applyThreadQ γ (1 : Qp).half.half s ∗
        (opened -∗ applyThreadQ γ (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, M}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half π' ={M, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (ghostVar γ.cur q π' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R ∗ ghostVar p (1 : Qp).half ρ ∗
        inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
        (lendHalf lw false -∗ unbumpWit lw -∗ srvBeOwnLentFull srv E lw) ∗
        crSwapOut γr lw E γ.ph s ∗
        (∃ (A : List EntryModel) (u : Bool) (g : GName), srvRLogLb γr.raft A ∗
          ⌜uint.nat (metaIdx D) = A.length ∧ imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
            claimOfP n.P D = kvClaim γr.kv A⌝ ∗ mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗
          incomingState incomingN g (incomingShares γ π newBk D E.γs γr A lw s')
            (incomingPermission E.γ newBk ρ) ∗ ghostVar g (1 : Qp).half IncomingPhase.installed) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  exact wp_ci_swapIncomingWith hSBNC hSnap CP γ ci s s' π γB j γc b be rt hk' hps' hok hle
    srv E d htie γr lw k0 γil n D hm h0 he hp p ρ0 ρ Tk R path P W Pk Pkh Qo i bm Pr Hk hbm hret
    _ (srvBeOwnLent_lend srv E lw)

end Perennial.EtcdGrove.etcd_dist.Skel
