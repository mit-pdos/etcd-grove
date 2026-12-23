/- The restore callback parses the original member key after UnsafeDelete.
The transaction remains live and its bucket generation has not changed. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvDeleteGen

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]

theorem batchLockedG_key (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (G : GoString → Nat) (c : Bool) (key : GoSlice) (kb : GoString) :
    txBytes st.tx st.nm key kb ∗ batchLockedG (GF := GF) γ P b st G c ⊢
      ∃ dq : DFrac, key ↦*{dq} kb ∗ (key ↦*{dq} kb -∗ batchLockedG γ P b st G c) := by
  unfold batchLockedG batchLockedWith writerG ownWTxG
  iintro ⟨#Hk, %t, %db, Ht, Hown,
    ⟨%hk, Htx, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, ⟨Hlive, Hwr⟩, Hrest⟩, Hg, Hwf⟩
  icases txBytes_acc st.tx st.nm key kb 1 (wView st.C st.S G) $$ [$Hk $Hlive] with
    ⟨%dq, Hkey, Hback⟩
  iexists dq
  iframe Hkey
  iintro Hkey
  ihave Hlive := Hback $$ Hkey
  iexists t, db
  iframe Ht Hown Hg Hwf
  iexists hk
  iframe

end Perennial.EtcdGrove.backend
