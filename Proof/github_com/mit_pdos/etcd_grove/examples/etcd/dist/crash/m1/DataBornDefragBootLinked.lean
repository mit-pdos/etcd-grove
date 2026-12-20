/- Defrag metadata from the MVCC image and the server's backend handles. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfLive
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClientLaws

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Record the opening image's persistent key fact before New consumes
its storage. Both fresh startup and restart use this representation. -/
theorem srvDf_openKeys (d : mvcc.KBReal) (Pk : IProp GF)
    (L : mvcc.Log) (c : Int) (u : Bool) (D : Data) :
    mvcc.api.mvccStorageForPre d Pk L c u D ⊢
      mvcc.api.mvccStorageForPre d Pk L c u D ∗ defragKeysOk d.γB d.P ∗ rdPool d.γB d.P d.be := by
  unfold mvcc.api.mvccStorageForPre
  iintro ⟨%h, H2, H3, #H4, H5, H6, H7, H8, H9, H10, H11, #Hvr, Hrest⟩
  isplitl
  · iframe H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hvr Hrest
    ipureintro; exact h
  iframe H4
  have himg := h.2.2.1
  obtain ⟨r, hkim, -⟩ := mvcc.snap.imageOk_keyImageM himg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := himg
  iunfold defragKeysOk
  iexists ((fkWInit d.P D, hvWInit d.P D), fkInit D, fkVals D)
  iframe Hvr
  ipureintro
  refine ⟨fkWInit_of_wf (mvcc.api.imgFkWfD d L r D hb hkim), rfl, ?_⟩
  intro k hk
  change mvcc.bucketKeyOk k at hk
  obtain ⟨rev, tail, rfl, hlen, -⟩ := hk
  rw [List.length_append, mvcc.revBytes_length]
  unfold bbolt.maxKeySize
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- The backend itself supplies its commit invariant. Its stop channels
identify which mode was opened, even after a change of lock predicate. -/
theorem srvDf_openMode (d : mvcc.KBReal) (path : GoString) (i0 : Fs.Ino)
    (gx : GName) (Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) :
    isBackendS d.γB d.P (mvcc.api.mvccW gx) Pk Pkh Sv d.be Pr Hk ∗
      isStopChansM d.γB d.P (mvcc.api.mvccW gx) Pk d.be (some i0) Pr ∗
      defragKeysOk d.γB d.P ∗ bFile d.γB path ∗ rdPool d.γB d.P d.be ⊢
      ∃ md : BMode .hasLC GF, ⌜md.tagOf = some i0⌝ ∗ srvBeDfAt d path md := by
  iintro ⟨#Hb, #Hsc, #Hkey, #Hfile, #Hpool⟩
  ihave #Hb' := Hb
  iunfold isBackendS at Hb'
  icases Hb' with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, ⟨%md, #Hcmt, #Htag⟩⟩
  iunfold isStopChansM at Hsc
  icases Hsc with ⟨%_, %_, %_, %_, #Hs⟩
  iunfold isStopChansAtM at Hs
  icases Hs with ⟨-, -, -, -, -, #Ht⟩
  ihave %he := bModeTag_agree d.γB md.tagOf (some i0) $$ [$Htag $Ht]
  iexists md; isplitr; · ipureintro; exact he
  iunfold srvBeDfAt
  iexists gx, Pk, Pkh, Sv, Pr, Hk
  iframe Hb Hcmt Htag Hkey Hfile Hpool

end Perennial.EtcdGrove
end
