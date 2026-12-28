/- Lean-first (no Rocq counterpart). I-S, I-W, I-B.

The member's selected ticket at the boundary with the live snapshot walk.
Take moves the current writer into the rename protocol. Install exposes
the closed boot stage to the new open and returns the replacement writer
through the SetBackend continuation. Local SaveSnap keeps the same writer.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-S. The same read mode and closed boot stage travel with
the running ticket and the ticket taken for rename. -/
def memberSelectedStore (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γA : ApplyNames)
    (ic : Cluster → Prop) : SrvStore etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let S := selectedStore (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i) L γd γf ic γA
  { S with Tk := memberSelectedTk c d bl i L γd γf γA
           Tkn := fun I J idx D =>
             iprop(S.Tkn I J idx D ∗ ⌜γA.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb) }

/-- I-S. At each server described by Mem the mode agrees with the member store. -/
theorem memberSelected_eq (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (γA : ApplyNames) (ic : Cluster → Prop) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat),
      let M := (memberSelectedSeam c d bl i π a L γw γd γf γA).modeAt s c0
      M.Mem s γr nid c0 →
      SrvLentAtEq M.Tk M.Rm M.Cb s γr nid (memberSelectedStore c d bl i L γd γf γA ic) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid c0 M hM
  obtain ⟨-, -, ⟨r, hr⟩, hloc⟩ := hM
  refine ⟨fun γB I J a => rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hr]; exact hloc
  · intro j Dj; rw [hr]; rfl
  · intro D' m hm
    exact bornSrvStore_idx (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i)
      L γd γf (image c d bl L) (fun _ _ _ _ => iprop(True)) ic D' m hm

/-- I-S. Keep the writer's name visible from installation to the next take.
Only the two tickets change. The directory, image, and floor are unchanged. -/
def memberSelectedStoreAt (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γ : ApplyNames)
    (ic : Cluster → Prop) (ρ : GName) (key : Option GName := none) : SrvStore etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let C := memberDataNU c d bl i
  let Wlb := seamLbStar c d i L γf
  let B := iprop(⌜γ.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)
  { memberSelectedStore c d bl i L γd γf γ ic with
    Tk := fun γB I _ a => iprop(selectedActiveAt C (image c d bl) sameImage L γd γf Wlb γB I a γ ρ key ∗ B)
    Tkn := fun I J j D => iprop(selectedTakenAt false C (image c d bl) sameImage L γd γf Wlb I J j D ρ γ key ∗ B) }

/-- I-S. Ordinary apply steps advance the bound and preserve the owner. -/
theorem memberSelected_mono_at (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (γ : ApplyNames) (ic : Cluster → Prop) (ρ : GName) (γB : BNames) (I J : Ino)
    (a a' : w64) (hle : uint.Z a ≤ uint.Z a') (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let S := memberSelectedStoreAt c d bl i L γd γf γ ic ρ key
    S.Tk γB I J a ⊢ S.Tk γB I J a' := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [memberSelectedStoreAt, selectedActiveAt]
  iintro ⟨⟨⟨%g, %u, %r, %hx, Hs, Hv, Hw⟩, Hm⟩, HB⟩
  iframe HB Hm
  iexists g, u, r
  iframe Hs Hv Hw
  ipureintro
  refine ⟨hx.1, hx.2.1, Nat.le_trans hx.2.2 ?_⟩
  have := uint_nat_eq a
  have := uint_nat_eq a'
  omega

/-- I-S. Specialize the directory operation to a single owner so taking
a ticket cannot hide which writer will be retired. -/
theorem memberSelected_take_at (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (γ : ApplyNames) (ic : Cluster → Prop) (ρ : GName) (c0 : Nat) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    takePinned L (memberSelectedStoreAt c d bl i L γd γf γ ic ρ key) c0 := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ∀ j, Timeless (seamLbStar c d i L γf j) := seamLbStar_timeless c d i L γf
  intro γB I J ai j hij hj
  simp only [memberSelectedStoreAt, memberSelectedStore, selectedStore, selectedActiveAt, bornSrvStore]
  iintro H1 H2 ⟨⟨Ht, Hm⟩, HB⟩ Hsv Hp Hnc
  let C := memberDataNU c d bl i
  have h := bornSrvStore_takeWith C (image c d bl) sameImage (seamLbStar c d i) L γd γf ic c0
    (fun _ : Unit => some ρ) (fun _ γb r b => selectedWriterB C γb r b ρ γ) key γB I J ai j hij hj
  dsimp only [bornSrvStore] at h
  imod h $$ H1 H2 [Ht Hm] Hsv Hp Hnc with
    ⟨Hnc, %D, %js, %src, ⟨%_, Hout⟩, Himg, Hheld⟩
  · iframe Hm; iexists ()
    icases Ht with ⟨%g, %u, %r, Hx, Hs, Hv, Hw, -⟩
    iexists g, u, r; iframe Hx Hs Hv Hw
  imodintro
  iframe Hnc
  iexists D, js, src
  iframe HB Himg Hheld
  iExactEq Hout; rfl

/-- I-S, I-B. Expose the boot stage for the hook on the opened database.
The inner continuation consumes the new quarter of cur and issues the next
ticket at the exact apply names selected by SetBackend. -/
theorem memberSelected_install (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ic : Cluster → Prop) (ρ0 : GName)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let T := fun δ ρ => memberSelectedStoreAt c d bl i L γd γf δ ic ρ key
    let Wlb := seamLbStar c d i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key ((T γ ρ0).Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          applyRegd γ -∗ inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              withBornWriteB γf key ((T (γ.withPh (futPhys π γB)) ρ).Tk γB i J j) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf Wlb k))) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro C T Wlb path E
  dsimp only [T, memberSelectedStoreAt]
  iintro Hwr Hwl #Hnz Hconf Htk
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨⟨Htk, #Hrd, %g, %hg, #Hcl⟩, Hfree⟩
  ihave Htk := (withBornWriteB_sep γf key _).2 $$ [$Htk $Hfree]
  have h := selectedStore_install C (image c d bl) sameImage (seamLbStar c d i) L γd γf
    (fun a b hab => walLbN_mono (memberNr c d i L) L γf a b hab)
    ρ0 g hg γ π j J old D γo F hlive rfl key
  imod h $$ Hcl Hnz Hwr Hwl Hconf Htk with
    ⟨%γt, %γc, %ρ, %gic, %gout, %Qr, %Qu, %Qo, %hRet, Hren, Hnew, Hout⟩
  imodintro
  iexists g, γt, γc, ρ, gic, gout, Qr, Qu, Qo
  iframe Hcl Hren Hnew
  isplitr
  · ipureintro; exact hg
  isplitr; · ipureintro; exact hRet
  iintro %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc
  imod Hout $$ %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc with
    ⟨Hnc, #Hret, Hst, Hwr, Hclose⟩
  imodintro
  iframe Hnc Hret Hst Hwr
  iintro Hcur
  imod Hclose $$ Hcur with ⟨Hact, Hname, Hino, Hrm⟩
  imodintro
  iframe Hname Hino Hrm
  icases (withBornWriteB_sep γf key _).1 $$ Hact with ⟨Hact, Hfree⟩
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree Hact
  isplitr; · iexact Hrd
  iexists g
  iframe Hcl
  ipureintro
  exact hg

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
