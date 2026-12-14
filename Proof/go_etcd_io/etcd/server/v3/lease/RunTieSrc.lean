/-
(#90 lease-timing, D1 (a) P3a2g) **The run bound's tie source from the lessor's invariant**: `runTieSrc_of_mu`, what
the expiry loop's caller (`revokeExpiredLeases`, P3b) passes `findExpiredLeases` at the boot's `start` and the
cluster's `cap`. Untrusted (a defs module).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.NoExpiryCond
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **A record's facts for the run bound's tie**: a live lease's record `xv e` that is not `forever`, under S3,
the cap and primacy, has a history `h` (the time share's) whose last entry `x` is at `ext + s` (a monotonic reading),
or the record has no monotonic reading and its wall is past Go's window (`xMonoCap`). -/
theorem lease.runTie_facts (s : Int) (ε : Nat) (pr : Prop) (t : Int) (e : _root_.Perennial.time.Time)
    (h : List XEntry) (hS : xS3) (hf : xv e ≠ xvForever) (ht : xTie s ε pr t (xv e) h)
    (hw : ¬ xvMono (xv e) → xWall (xv e)) :
    ∃ x, x ∈ h ∧ ((e.hasMono = true ∧ x.m = sint.Z e.ext' + s) ∨ (e.hasMono = false ∧ xWall (xv e))) := by
  have mem : ∀ x, h.getLast? = some x → x ∈ h := fun x hl => by
    rw [List.getLast?_eq_some_iff] at hl
    obtain ⟨ys, rfl⟩ := hl
    simp
  rcases ht hS with h1 | ⟨hnm, x, hl, -, -⟩ | ⟨hm, -, x, hl, -, hxm, -⟩
  · exact absurd h1 hf
  · refine ⟨x, mem x hl, Or.inr ⟨?_, hw hnm⟩⟩
    cases hh : e.hasMono
    · rfl
    · exact absurd ((xvMono_xv e).2 hh) hnm
  · exact ⟨x, mem x hl, Or.inl ⟨(xvMono_xv e).1 hm, hxm⟩⟩

/-- **The run bound's tie source** (`runTieSrc`) from the lessor `γl`'s reader-side invariant, its TTL pin `Wt` with
the pin's law at the cap bit `cap` (`srvWlt`'s), and the lessor's cap bit `lessorCap γl cap` (what `xMonoCap` is
at). -/
theorem lease.runTieSrc_of_mu (γl : GName) (q : Qp) (start : Nat) (cap : Bool)
    (Wt : GName → w64 → Int → IProp GF) :
    lessorRdInv (GF := GF) γl ∗ lessorTtlPin γl Wt ∗
      □ (∀ (id : w64) (t : Int), Wt γl id t -∗ ⌜cap = true → t = 946080000⌝) ∗ lessorCap γl cap ⊢
      lease.runTieSrc γl q start cap := by
  iintro ⟨#Hrdi, #HWp, #Hlaw, #Hcap⟩
  iunfold lease.runTieSrc
  imodintro
  iintro %hR %_hL %M %dc %id %e %hdc Htm Hxe
  have hS : xS3 := xS3.intro (etcdLeaseR_reading (etcdLeaseRS_lease hR.1))
  iunfold lessorTimeMuT at Htm
  iunfold lessorTimeMuX at Htm
  icases Htm with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, #HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold xexpFrag at Hxe
  icases Hxe with ⟨%γt', #Hp', Hel⟩
  ihave %Eγ := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst Eγ
  ihave %HXe := ghost_map_lookup $$ HX Hel
  ihave %Hcapt := lessorCap_pinT γl γt cap $$ [$Hp $Hcap]
  by_cases hf : xv e = xvForever
  · -- `forever`: the zero arm
    have h0 : xvForever = (W64 0, W64 0) := rfl
    rw [h0] at hf
    imodintro
    inext
    inext
    isplitl [Hep HX Hxh Hhs Hpt Hfz Hes]
    · iunfold lessorTimeMuT
      iunfold lessorTimeMuX
      iexists γt, ε, X, H, s, T
      iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
      ipureintro; exact ⟨HXM, HXH, HPF⟩
    isplitl [Hel]
    · iunfold xexpFrag; iexists γt; iframe Hp Hel
    iunfold remRunTie
    iright
    iexists DFrac.own q.half, e
    isplitr
    · ipureintro; rfl
    ileft
    ipureintro; exact ⟨congrArg Prod.fst hf, congrArg Prod.snd hf⟩
  -- a history: its lower bound, the tie's last entry
  obtain ⟨γh, hγh⟩ := Option.isSome_iff_exists.1 (HXH id (xv e) HXe hf)
  icases (BigSepM.bigSepM_lookup_acc hγh).1 $$ Hhs with ⟨Hm, Hacc⟩
  iunfold xhistMu at Hm
  icases Hm with ⟨#Hhe, %h, Ha, %Hth⟩
  ihave #Hlb := monoListLbOwn_get γh _ h $$ Ha
  ihave Hhs := Hacc $$ [Ha]
  · iunfold xhistMu; iframe Hhe; iexists h; iframe Ha; ipureintro; exact Hth
  have hw : ¬ xvMono (xv e) → xWall (xv e) := fun hnm =>
    (HPF.2.2 hS (Hcapt.trans hR.2) hdc id (xv e) HXe (fun h => h) hf).resolve_left hnm
  obtain ⟨x, hxh, hdj⟩ := lease.runTie_facts (sint.Z s) ε (dc ≠ chan.nil) _ e h hS hf (Hth.1 _ HXe) hw
  ihave Htm : lessorTimeMuT (GF := GF) γl M dc q $$ [Hep HX Hxh Hhs Hpt Hfz Hes]
  · iunfold lessorTimeMuT
    iunfold lessorTimeMuX
    iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  ihave Hxe : xexpFrag (GF := GF) γl id q (xv e) $$ [Hel]
  · iunfold xexpFrag; iexists γt; iframe Hp Hel
  ihave #Hlbx : xhistLb (GF := GF) γl id h $$ []
  · iunfold xhistLb; iexists γt, γh; iframe Hp Hhe Hlb
  imod (xhistLb_ext_ttl (GF := GF) γl Wt cap id h x ⊤ (fun _ _ => CoPset.mem_full) hxh)
    $$ [$Hrdi $Hlbx $HWp $Hlaw] with Hb
  imodintro
  inext
  inext
  icases Hb with ⟨%b, #Hab, %Hbx, %Ht⟩
  iframe Htm Hxe
  iunfold remRunTie
  iright
  iexists DFrac.own q.half, e
  isplitr
  · ipureintro; rfl
  iright
  iexists b, s, x.t, x.m
  iframe Hab Hs
  isplitr
  · ipureintro; exact Ht
  isplitr
  · ipureintro; exact Hbx hS
  ipureintro; exact hdj

end proof

end EtcdGrove
end Perennial
