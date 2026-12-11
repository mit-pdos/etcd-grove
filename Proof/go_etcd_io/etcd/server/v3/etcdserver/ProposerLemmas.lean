/-
Lemmas of the request path's proposer side (`InvProposer.lean`): minting a proposal's fresh
token with its id's claim (`srv_claim_mint`), the request with its header (`irrIs_of_noHdr`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Lemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

theorem idClusterN_mintN : (↑idClusterN : CoPset) ⊆ ⊤ \ ↑srvMintN :=
  mask_ndot_ne' nroot "idutil_cluster" "server_mint" (by decide)

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

instance idClaim_timeless (γi : IdNames) (id : w64) (d : List w8) (γf : GName) :
    Timeless (idClaim (GF := GF) γi id d γf) := by
  unfold idClaim; infer_instance

instance idClaimAny_timeless (γi : IdNames) (id : w64) (d : List w8) (γf : GName) :
    Timeless (idClaimAny (GF := GF) γi id d γf) := by
  unfold idClaimAny; infer_instance

/-- **Claiming a fresh id for the proposal's data mints the data's fresh token**: the data
decode to a request whose id is `id`, unclaimed until now, so no token of the data exists (every
token is of data claimed under their id). The claim records the proposer's floor `F` (a certified
log its client saw; the vertical slice's unit V2) at a fresh ghost name `γf` (`floorAt`). -/
theorem srv_claim_mint (ρ : ReqNames) (E : apply.AEnv GF) (g : Loc) (id : w64) (d : List w8)
    (rq : apply.IRRModel) (F : mvcc.Log)
    (Hd : apply.irrDecode d = some rq) (Hid : apply.irrId rq = some id)
    (Hp : idPfx id = ρ.ids.pfx) :
    ⊢ idGen (GF := GF) ρ.ids g (srvFloorFact E) -∗ srvMintInv ρ -∗ idUnclaimed ρ.ids id -∗
      srvApi.kvLogLb E.γs F ={⊤}=∗
      ∃ γf : GName, idClaim ρ.ids id d γf ∗ floorAt γf F ∗ srvPropFresh ρ.raft d := by
  iintro #Hg #Hm Hu #HF
  imod dghostVar_alloc (GF := GF) F with ⟨%γf, Hγ⟩
  imod dghostVar_persist γf 1 F $$ Hγ with #Hγ
  ihave #Hfl : floorAt (GF := GF) γf F $$ []
  · iunfold floorAt; iexact Hγ
  iunfold srvMintInv at Hm
  icases Hm with ⟨#Hm, -⟩
  iunfold srvPropMint at Hm
  iinv Hm with >Hi Hclose
  icases Hi with ⟨%Fm, HF', HFs⟩
  cases hF : Fm !! d with
  | some u =>
    ihave Hd' := (BigSepM.bigSepM_lookup_acc (Φ := fun d (_u : Unit) => iprop(∃ (rq : apply.IRRModel) (id : w64),
        ⌜apply.irrDecode d = some rq ∧ apply.irrId rq = some id⌝ ∗
        ∃ γf : GName, idClaimAny (GF := GF) ρ.ids id d γf)) hF).1 $$ HFs
    icases Hd' with ⟨⟨%rq', %id', %Hdec, %γ', #Hc⟩, -⟩
    obtain ⟨h1, h2⟩ := Hdec
    rw [Hd] at h1; cases h1
    rw [Hid] at h2; cases h2
    iexfalso
    iapply idClaim_unclaimed $$ Hc Hu
  | none =>
    imod idClaim_make ρ.ids g (srvFloorFact E) id d γf (⊤ \ ↑srvMintN) idClusterN_mintN
      $$ Hg Hu %Hp [] with #Hc
    · imodintro
      iunfold srvFloorFact
      iunfold srvFloorFacts
      iexists F
      iunfold srvApi.kvLogLb at HF
      iframe Hfl HF
    imod ghost_map_insert d () hF $$ HF' with ⟨HF', Hfr⟩
    imod Hclose $$ [HF' HFs] with -
    · inext
      iexists (Fm.insert d ())
      iframe HF'
      iapply (BigSepM.bigSepM_insert (Φ := fun d (_u : Unit) => iprop(∃ (rq : apply.IRRModel) (id : w64),
        ⌜apply.irrDecode d = some rq ∧ apply.irrId rq = some id⌝ ∗
        ∃ γf : GName, idClaimAny (GF := GF) ρ.ids id d γf)) hF).2
      iframe HFs
      iexists rq, id
      isplitr
      · ipureintro; exact ⟨Hd, Hid⟩
      iexists γf
      iapply idClaimAny_of
      iexact Hc
    imodintro
    iexists γf
    iframe Hc Hfl
    iunfold srvPropFresh
    iexact Hfr

end lemmas

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The request with its header set (and the header field read-only from then on), with every exported
field `proto.Marshal` reads and the presence-only sub-messages' unknown fields (`internalRaftRequestFullIs`,
kvscw-r1, kvscw-r1d; F1's fix: every `unknownFields`, the header's from the caller). -/
theorem irrIs_of_noHdr (p h : Loc) (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    irrNoHdrIs (GF := GF) p rq ∗
      structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦□ h ∗ apply.headerIs h hm ∗
      apply.ufRoIs etcdserverpb.RequestHeader h ⊢
    apply.internalRaftRequestFullIs p (apply.withHeader rq hm) := by
  iintro ⟨Hno, #Hh, #Hhm, #Hhuf⟩
  iunfold irrNoHdrIs at Hno
  icases Hno with ⟨⟨%Hpn, #HID, #H1, #H2, #H3, #H4, #H5f, #H6, #H7, #H8, #H9, #Hrc, #Hlp, #H10f, #H11f, #H12f,
    #H13, #H14, #H15, #H16, #H17, #H18, #H19, #H20f, #H21f, #H22, #H23, #H24, #H25, #H26, #H27,
    #H28, #H29, #H30f⟩, #Huf⟩
  -- the presence-only sub-messages (kvscw-r1d): their presence for the applier's view, their unknown fields for
  -- `irrMarshalExtraIs`
  ihave #H10 := apply.irrField_presentUf _ _ _ _ $$ H10f
  ihave #H11 := apply.irrField_presentUf _ _ _ _ $$ H11f
  ihave #H12 := apply.irrField_presentUf _ _ _ _ $$ H12f
  ihave #H20 := apply.irrField_presentUf _ _ _ _ $$ H20f
  ihave #H21 := apply.irrField_presentUf _ _ _ _ $$ H21f
  -- the compaction and `DowngradeVersionTest` fields: the applier's view and the rest
  ihave #H5' := H5f
  icases H5' with ⟨%lc, #Hc, #Hcs⟩
  ihave ⟨#Hcw, #Hcp⟩ := apply.optReqIs_sep lc rq.compaction apply.compactionIs
    (fun c _ => apply.compactionPhysIs c) $$ Hcs
  ihave #H30' := H30f
  icases H30' with ⟨%ld, #Hd, #Hds⟩
  ihave #Hdp := apply.downgradeVersionTestIs_present _ _ $$ Hds
  ihave #H5 : apply.irrField p go!"Compaction" (fun l => apply.optReqIs l rq.compaction apply.compactionIs) $$ []
  · iexists lc; iframe Hc; iexact Hcw
  ihave #H30 : apply.irrField p go!"DowngradeVersionTest" (fun l => apply.presentIs l rq.downgradeVersionTest) $$ []
  · iexists ld; iframe Hd; iexact Hdp
  iunfold apply.internalRaftRequestFullIs
  isplitr
  · iunfold apply.internalRaftRequestIs
    simp only [apply.withHeader]
    iframe #
    isplitr
    · ipureintro; exact Hpn
    iexists h
    iframe #
    simp only [apply.optReqIs]
    iexact Hhm
  iunfold apply.irrMarshalExtraIs
  rw [show apply.irrUfNoHdrIs (GF := GF) p (apply.withHeader rq hm) = apply.irrUfNoHdrIs p rq from rfl]
  simp only [apply.withHeader]
  isplitr
  · iexists lc; iframe Hc; iexact Hcp
  iframe H10f H11f H12f H20f H21f
  isplitr
  · iexact H30f
  isplitr
  · iexact Huf
  iexists h
  iframe Hh
  simp only [apply.optReqIs]
  iexact Hhuf

end heap

end EtcdGrove
end Perennial
