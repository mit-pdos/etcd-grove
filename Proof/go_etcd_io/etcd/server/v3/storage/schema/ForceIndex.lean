/- The restore path resets both fields in an ordinary batch. With decreasing
indices allowed there is no read of the previous value. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Spec.encoding.binary.bigEndian__PutUint64
public import Perennial.Proof.encoding.binary.Base

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

def schema.forcePut (t : Loc) (k : GoString) (x : w64) (P Q : IProp GF) : IProp GF :=
  iprop(∀ (bk : GoInterface) (key val : GoSlice),
    {{ globalAddr schema.Meta ↦□ bk ∗ key ↦*□ k ∗ val ↦* u64Be x ∗ P }}
      (App (App (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"UnsafePut"))
        (Val #bk)) (Val #key)) (Val #val))
    {{ RET #(); Q }})

/-- A locked transaction with two writes left and its deferred unlock. -/
def schema.forceReady (t : Loc) (index term : w64) (R : IProp GF) : IProp GF :=
  iprop(∃ T0 T1 T2 : IProp GF, T0 ∗ schema.forcePut t schema.ciKeyBytes index T0 T1 ∗
    schema.forcePut t schema.termKeyBytes term T1 T2 ∗
    (T2 -∗ ∀ Φ, ▷ (R -∗ Φ #()) -∗
      WP (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"Unlock")) (Val #())) {{ Φ }}))

variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.unsafeUpdateConsistentIndex.wp_proofForce
    (hP : binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG))
    (t : Loc) (index term : w64) (hindex : index ≠ W64 0) (hterm : term ≠ W64 0)
    (T0 T1 T2 : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ T0 ∗
       schema.forcePut t schema.ciKeyBytes index T0 T1 ∗ schema.forcePut t schema.termKeyBytes term T1 T2 }}
      (App (App (App (App (Val (@! schema.unsafeUpdateConsistentIndex))
        (Val #(interface.mkOk (go.GoType.PointerType backend.batchTxBuffered.ty) #t)))
        (Val #index)) (Val #term)) (Val #true))
    {{ RET #(); T2 }} := by
  wp_start as ⟨HT0, Hci, Hterm⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨-, #Hbe, -⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, ⟨%ck, #Hck, #Hckb⟩, ⟨%tk, #Htk, #Htkb⟩, -⟩
  wp_auto
  wp_if_destruct
  · contradiction
  wp_apply (wp_slice_make2 (V := w8) (t := go.byte)) as %bs1 ⟨Hbs1, -⟩
  · ipureintro; decide
  wp_apply wp_bePutUint64 hP _ bs1 _ index (by simp) $$ [$Hbs1] as Hbs1
  try wp_auto
  iunfold schema.forcePut at Hci
  ihave Hput := Hci $$ %mb %ck %bs1
  wp_apply Hput $$ [$Hmb $Hckb $Hbs1 $HT0] as HT1
  try wp_auto
  wp_if_destruct
  rotate_left
  · apply False.elim; apply hterm; word
  wp_apply (wp_slice_make2 (V := w8) (t := go.byte)) as %bs2 ⟨Hbs2, -⟩
  · ipureintro; decide
  wp_apply wp_bePutUint64 hP _ bs2 _ term (by simp) $$ [$Hbs2] as Hbs2
  iunfold schema.forcePut at Hterm
  ihave Hput := Hterm $$ %mb %tk %bs2
  wp_apply Hput $$ [$Hmb $Htkb $Hbs2 $HT1] as HT2
  try wp_auto
  iapply HΦ $$ HT2

end Perennial.EtcdGrove
