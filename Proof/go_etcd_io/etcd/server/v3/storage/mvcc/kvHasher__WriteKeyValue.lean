/-
The proof of `Spec/.../mvcc/kvHasher__WriteKeyValue.lean` (prove-etcdint3, 2026-11-21; until then an
axiom).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__WriteKeyValue
public import Spec.hash.crc32.digest__Write
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__shouldWriteKeyValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.kvHasher.WriteKeyValue.wp_proof
    (hSW : mvcc.kvHasher.shouldWriteKeyValue.spec (GF := GF) (hG := hG))
    (hWrite : hash.crc32.digest.Write.spec (GF := GF) (hG := hG)) :
    mvcc.kvHasher.WriteKeyValue.spec (GF := GF) (hG := hG) := by
  intro hp h keep dq K key val k v dk dv
  wp_start as ⟨Hh, Hok, %Hk, Hkeep, Hkey, Hval⟩
  iunfold mvcc.kvHasherOk at Hok
  icases Hok with ⟨%d, %tab, %c, %Hhash, Hd, #Ht⟩
  ihave #Hc32 : isPkgInit (PROP := IProp GF) pkg_id.hash.crc32 $$ []
  · iPkgInit
  wp_auto
  wp_apply (hSW hp h keep dq K key k dk) $$ [$Hh $Hkeep $Hkey] as %b ⟨Hh, Hkeep, Hkey⟩
  · ipureintro; exact Hk
  cases b
  · -- not hashed
    wp_auto
    iapply HΦ
    iframe Hh Hkeep Hkey Hval
    iunfold mvcc.kvHasherOk
    iexists d, tab, _
    iframe Hd Ht
    ipureintro; exact Hhash
  wp_auto
  rw [Hhash]
  wp_auto
  wp_apply hWrite $$ [Hd Hkey] as ⟨Hd, Hkey⟩
  · iframe Ht; iframe
  wp_auto
  rw [Hhash]
  wp_auto
  wp_apply hWrite $$ [Hd Hval] as ⟨Hd, Hval⟩
  · iframe Ht; iframe
  iapply HΦ
  iframe Hh Hkeep Hkey Hval
  iunfold mvcc.kvHasherOk
  iexists d, tab, _
  iframe Hd Ht
  ipureintro; exact Hhash

end proof

end EtcdGrove
end Perennial
