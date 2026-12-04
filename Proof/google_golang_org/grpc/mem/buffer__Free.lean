/-
Proof of `Spec/google_golang_org/grpc/mem/buffer__Free.lean` (grpc-mem, 2026-12-03): `refs.Add(-1)` in the
buffer's invariant; a reference that is not the last gives its share back; the last one (`refs` 1 to 0) gets
the whole buffer (its share and the invariant's make `1`), leaves the invariant dead, puts the bytes back in
the pool and the object in `bufferObjectPool`.
-/
module

public import Spec.google_golang_org.grpc.mem.buffer__Free
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.sync.Link
public import Perennial.Std.Qextra

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

theorem grpc.mem.buffer__Free.wp_proof : grpc.mem.buffer__Free.spec (GF := GF) (hG := hG) := by
  intro l k bs
  wp_start as H
  rw [grpc.mem.memRootBuf_unseal]
  unfold grpc.mem.memRootBufDef
  icases H with ⟨%γa, %γc, %sl, %d, %p, %Hnn, #Hinv, Hsh, -, #Hpool, #Hm, #Ha, #Hs⟩
  wp_auto
  wp_apply_core sync.atomic.Int32.wp_Add (l.[google_golang_org.grpc.mem.buffer, go!"refs"]) (W32 (-1))
    $$ [] [-]
  · iexact Ha
  iinv Hinv with Hbody Hclose
  all_goals (try exact (fun _ _ => CoPset.mem_full))
  iunfold grpc.mem.memInv at Hbody
  icases Hbody with (⟨%r, %D, >Href, >%Hb, >HC, >HshI, >Hod, >Hpl, >Hdd, Hcap⟩ | >Hdead)
  · iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑grpc.mem.memN from Std.LawfulSet.empty_subset)
    iintro Hcl2
    inext
    iexists _
    iframe Href
    iintro Href
    imod Hcl2 with -
    rcases Nat.lt_or_ge 1 r with hr | hr
    · -- not the last reference: its share goes back
      ihave HshI := (grpc.mem.memShare_fracA_split γa l sl bs (2 ^ 32 - r - 1) 0 (2 ^ 32 - (r - 1) - 1)
        (by omega)).2 $$ [HshI Hsh]
      · iframe
      imod Hclose $$ [Href HC HshI Hod Hpl Hdd Hcap] with -
      · inext
        iunfold grpc.mem.memInv
        ileft
        iexists r - 1, D
        have e : (W32 (r : Int) + W32 (-1)) = W32 ((r - 1 : Nat) : Int) := by word
        rw [e]
        iframe
        ipureintro; omega
      imodintro
      wp_auto
      wp_if_destruct
      · exfalso; word
      wp_if_destruct
      · iapply HΦ; itrivial
      · exfalso; word
    · -- the last reference
      have hr1 : r = 1 := by omega
      subst hr1
      ihave Hfull := (grpc.mem.memShare_fracA_split γa l sl bs (2 ^ 32 - 1 - 1) 0 (2 ^ 32 - 1)
        (by omega)).2 $$ [HshI Hsh]
      · iframe
      rw [grpc.mem.fracA_full]
      unfold grpc.mem.memShare
      icases Hfull with ⟨Hg, Hdata, Hroot, Hbytes⟩
      imod Hclose $$ [Hg] with -
      · inext
        iunfold grpc.mem.memInv
        iright
        iexact Hg
      imodintro
      wp_auto
      unfold grpc.mem.isBufferPool grpc.internal.mem.isPoolUpTo
      icases Hpool with ⟨-, #HP⟩
      ihave #HPd := HP $$ %d %bs.length
      wp_apply HPd $$ [Hdd Hbytes Hcap]
      · unfold grpc.internal.mem.ownBuf
        iexists sl, bs
        iframe
        ipureintro; rfl
      ihave #Hfact : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
          (hG := hG) : IProp GF) $$ []
      · iapply isPkgInit_access $$ Hm
      unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
      icases Hfact with ⟨⟨%f, %Hf, #Hbop⟩, -⟩
      rw [sync.atomic.ownInt32_unseal]
      unfold sync.atomic.ownInt32Def
      wp_apply sync.Pool.wp_Put (globalAddr _root_.Perennial.google_golang_org.grpc.mem.bufferObjectPool) f
          iprop(True) _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj _
        $$ [Href Hdata Hroot Hod Hpl]
      · iframe #
        unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj
        iexists l, (⟨⟨zero_val _, W32 ↑(1 : Nat) + W32 (-1)⟩, slice.nil, null, null, GoInterface.nil⟩ :
          google_golang_org.grpc.mem.buffer)
        isplitr
        · ipureintro; rfl
        iapply typedPointsto_combine l _ (DFrac.own 1) Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_end
  · unfold grpc.mem.memShare
    icases Hsh with ⟨Hg, -⟩
    icombine Hdead Hg gives %Hv
    exfalso; exact Qp_one_add_not_le _ Hv.1

end proof

end EtcdGrove
end Perennial
