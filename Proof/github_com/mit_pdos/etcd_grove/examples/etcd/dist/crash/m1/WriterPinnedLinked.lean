/- Lean-first. I-S, I-B. The server's ticket type stays fixed when a snapshot
changes the physical backend. The running ticket and the rename ticket carry
the same half of the name held by the timer row. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseGeneration
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberTicketLinked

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

def memberPinnedTk (L : GooseLocalGS etcdDistGF) (γd γf : GName) (δ : ApplyNames) (p : GName)
    (γB : BNames) (I J : Ino) (idx : w64) (key : Option GName := none) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (φ : ApplyPhys) (ρ : GName), ghostVar p (1 : Qp).half ρ ∗ applyRegd (δ.withPh φ) ∗
    (memberSelectedStoreAt c d bl i L γd γf (δ.withPh φ) (fun _ => True) ρ key).Tk γB I J idx)

def memberPinnedStore (L : GooseLocalGS etcdDistGF) (γd γf : GName) (δ : ApplyNames)
    (ic : Cluster → Prop) (p : GName) (key : Option GName := none) : SrvStore etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  { memberSelectedStore c d bl i L γd γf δ ic with
    Tk := fun B I J a => memberPinnedTk c d bl i L γd γf δ p B I J a key
    Tkn := fun I J j D => iprop(∃ (φ : ApplyPhys) (ρ : GName), ghostVar p (1 : Qp).half ρ ∗ applyRegd (δ.withPh φ) ∗
      (memberSelectedStoreAt c d bl i L γd γf (δ.withPh φ) ic ρ key).Tkn I J j D) }

def memberPinnedSeam (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (p : GName) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := fun B I J a => memberPinnedTk c d bl i L γd γf δ p B I J a none
  { memberSelectedSeam c d bl i π a L γw γd γf δ with
    rowOk := spenderRowOk (memberDataNU c d bl i).γr
    leaseWal := true
    Tk := tk
    TkS := fun s _ γB i0 J idx =>
      iprop(tk γB i0 J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

theorem memberPinned_mono_ticket (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (p : GName) (γB : BNames) (I J : Ino) (a a' : w64) (hle : uint.Z a ≤ uint.Z a') (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    memberPinnedTk c d bl i L γd γf δ p γB I J a key ⊢ memberPinnedTk c d bl i L γd γf δ p γB I J a' key := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold memberPinnedTk
  iintro ⟨%φ, %ρ, Hp, #Hreg, Ht⟩
  iexists φ, ρ
  iframe Hp Hreg
  iapply memberSelected_mono_at c d bl i L γd γf (δ.withPh φ) (fun _ => True) ρ γB I J a a' hle key $$ Ht

/-- I-S. The take carries both the pin and the selected writer unchanged. -/
theorem memberPinned_take (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ic : Cluster → Prop) (p : GName) (c0 : Nat) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    takePinned L (memberPinnedStore c d bl i L γd γf δ ic p key) c0 := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γB I J ai j hij hj
  simp only [memberPinnedStore, memberPinnedTk, memberSelectedStoreAt, memberSelectedStore, selectedStore, bornSrvStore]
  iintro H1 H2 ⟨%φ, %ρ, Hpin, #Hreg, Htk⟩ Hsv Hp Hnc
  have h := memberSelected_take_at c d bl i L γd γf (δ.withPh φ) ic ρ c0 key γB I J ai j hij hj
  simp only [memberSelectedStoreAt, memberSelectedStore, selectedStore, bornSrvStore] at h
  imod h $$ H1 H2 Htk Hsv Hp Hnc with ⟨Hnc, %D, %js, %src, Hout, Himg, Hheld⟩
  imodintro
  iframe Hnc
  iexists D, js, src
  iframe Himg Hheld
  iexists φ, ρ
  iframe Hpin Hreg Hout

/-- I-L, I-S. The initial receipt includes the writer and its open binding. Use
its retirement name for the initial timer and keep its registration in
the ticket. The caller supplies half of a fresh pin for that name. -/
theorem memberPinned_seed (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γ : ApplyNames)
    (γB : BNames) (I J : Ino) (a : w64) (st : ApplyState) (Rw : TRow etcdDistGF) (Lk : TLink etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ (1 : Qp).half.half st ∗
      (∃ ρ : GName, (memberSelectedStoreAt c d bl i L γd γf γ (fun _ => True) ρ).Tk γB I J a) ⊢
      |={⊤}=> applyThreadQ γ (1 : Qp).half.half st ∗ ∃ ρ : GName,
        ∀ p : GName, ghostVar p (1 : Qp).half ρ -∗ memberPinnedTk c d bl i L γd γf γ p γB I J a := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hi, Hst, Htk⟩
  imod applyRegd_of_threadQ (Rw := Rw) γ (1 : Qp).half.half st Lk $$ Hi Hst with ⟨Hst, #Hreg⟩
  icases Htk with ⟨%ρ, Htk⟩
  imodintro
  iframe Hst
  iexists ρ
  iintro %p Hp
  iunfold memberPinnedTk
  iexists γ.ph, ρ
  iframe Hp
  rw [show γ.withPh γ.ph = γ from rfl]
  iframe Hreg Htk

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
