/-
**What `EtcdServer.LeaseHandler`'s proof needs of the lease-primary functions' posts** (lease timing S5
stage B, #90, 2026-12-07): the bridges from `leaseRenewAsPrimary`'s and `leaseTimeToLiveAsPrimary`'s posts to
what leasehttp's handler asks of its functions (`leasehttp.renewFnOk`, `ttlFnOk`). Lean-first.

* `leasehttp.handlerErrOk_of_leaseErrVar`, `leasehttp.handlerErrOk_of_applyErrIs`: the functions' errors (the
  lessor's leaf errors, an `applyErrIs` error) are ones the handler classifies and prints.
* `leasehttp.hdrOwn_freeze`, `leasehttp.keysOwn_freeze`, `leasehttp.ttlPrimaryResp_freeze`: the time-to-live
  response `leaseTimeToLiveAsPrimary` builds (owned), frozen at a value with its header set, and (since
  `lease-fix4`, 2026-12-07: empty unknown fields, keys within `ttlKeysSmall`) its internal response's encoding
  below `proto.Marshal`'s `2 ^ 48` (`leasehttp.intRespK_size`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.lease.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TtlKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A lessor error variable's value is an error the lease handler can classify and print**: a leaf
pointer error without an `Is` method (`errors.errorIsTree_leaf`), whose `Error()` returns. -/
theorem leasehttp.handlerErrOk_of_leaseErrVar [_root_.Perennial.errors.Assumptions] (g : GoString) (e : GoInterfaceOk) :
    go_etcd_io.etcd.server.v3.lease.leaseErrVar (GF := GF) g ⊢
      globalAddr g ↦□ GoInterface.ok e -∗ leasehttp.handlerErrOk (GoInterface.ok e) := by
  iintro #Hv #Hg
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hv
  icases Hv with ⟨%e', #He', %Hp, %m, #Hm⟩
  icombine Hg He' gives %Heq
  cases Heq
  unfold leasehttp.handlerErrOk
  iright
  iexists e
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    iapply Hm
    inext
    iapply HΦ
  unfold http.errTreeOk
  iintro !> %target %Ht
  iexists (· = GoInterface.ok e), (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ Hp.1⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ Hp.2.1 Hp.2.2.1

/-- **An `applyErrIs` error is one the lease handler can classify and print**: its exact tree
(`applyErrIs_tree`) and its message (`errKeyMsg`). -/
theorem leasehttp.handlerErrOk_of_applyErrIs [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ leasehttp.handlerErrOk err := by
  iintro #H
  ihave #Ht := applyErrIs_tree err $$ H
  iunfold applyErrIs at H
  icases H with ⟨-, #Hk, -⟩
  iunfold errKeyMsg at Hk
  unfold leasehttp.handlerErrOk
  icases Hk with (%Hn | ⟨-, %ei, %He, #Hm⟩)
  · ileft; ipureintro; exact Hn
  iright
  iexists ei
  isplitr
  · ipureintro; exact He
  isplitr
  · iintro !> %Φ HΦ
    iunfold errMsgOk at Hm
    icases Hm with ⟨%m, #Hm⟩
    iapply Hm
    inext
    iapply HΦ
  unfold http.errTreeOk
  iintro !> %target %Hpt
  ihave ⟨%S, %M, #Htr, %HS⟩ := Ht $$ %target
  iexists S, M
  isplitr
  · ipureintro; subst He; exact ⟨HS.1, HS.2 Hpt⟩
  iexact Htr

/-- **An owned `ResponseHeader` with valid unknown fields, frozen** (`EtcdPb.hdrDecSt_freeze`'s proof, at an
owned unknown-fields slice without its spare capacity). -/
theorem leasehttp.hdrOwn_freeze (l : Loc) (v : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader)
    (uf : List w8) (hu : ufWire EtcdPb.respHeaderSchema uf) (E : CoPset) :
    (l ↦ v ∗ v.unknownFields' ↦* uf : IProp GF) ⊢
      |={E}=> EtcdPb.hdrRoC l ⟨v.ClusterId', v.MemberId', v.Revision', v.RaftTerm', v.LeaderId', uf⟩ := by
  unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
  iintro ⟨Hl, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, a3, a4, a5, us, sc⟩
  try simp only
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClusterId with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberId with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RaftTerm with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaderId with #H5
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader l st sc us uf E
    (by show ufWire (pbSchemaOf go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader.ty) uf
        rw [pbSchemaOf_respHeader]; exact ufWire_nilSchema hu)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · isplitr; · iexact H1
    isplitr; · iexact H2
    isplitr; · iexact H3
    isplitr; · iexact H4
    iexact H5
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- **Owned key slices, frozen** (`EtcdPb.keysFz`). -/
theorem leasehttp.keysOwn_freeze (E : CoPset) : ∀ kbs : List GoSlice,
    ([∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝ : IProp GF) ⊢
      |={E}=> ∃ ks : List (List w8), EtcdPb.keysFz kbs ks
  | [] => by
    iintro -
    imodintro
    iexists []
    unfold EtcdPb.keysFz
    iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
    iempintro
  | kb :: kbs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%k, Hk, -⟩, Hr⟩
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    imod leasehttp.keysOwn_freeze E kbs $$ Hr with ⟨%ks, #Hks⟩
    imodintro
    iexists k :: ks
    unfold EtcdPb.keysFz
    iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
    isplitl
    · iexact Hk
    iexact Hks

/-- **Owned key slices of known bytes, frozen** (`EtcdPb.keysFz`). -/
theorem leasehttp.keysOwn2_freeze (E : CoPset) : ∀ (kbs : List GoSlice) (kss : List (List w8)),
    ([∗list] kb;k ∈ kbs;kss, kb ↦* k : IProp GF) ⊢ |={E}=> EtcdPb.keysFz kbs kss
  | [], [] => by
    iintro -
    imodintro
    unfold EtcdPb.keysFz
    iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
    iempintro
  | [], _ :: _ => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | _ :: _, [] => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | kb :: kbs, k :: ks => by
    iintro H
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).1 $$ H with ⟨Hk, Hr⟩
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    imod leasehttp.keysOwn2_freeze E kbs ks $$ Hr with #Hks
    imodintro
    unfold EtcdPb.keysFz
    iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
    isplitl
    · iexact Hk
    iexact Hks

/-- **The internal response of a time-to-live answer with keys within `ttlKeysSmall`**: below
`proto.Marshal`'s `2 ^ 48` (a header of five varints and no unknown fields, three varints, the keys). -/
theorem leasehttp.intRespK_size (hd : EtcdPb.HdrC) (i x t : w64) (kss : List (List w8))
    (hu : hd.uf = []) (hk : ttlKeysSmall kss) :
    EtcdPb.leaseIntRespSize ⟨some ⟨some hd, i, x, t, kss, []⟩, []⟩ < 2 ^ 48 := by
  have hv : ∀ y : w64, EtcdPb.varSize y ≤ 11 := fun y => by
    unfold EtcdPb.varSize
    split
    · omega
    · have h1 : uint.nat y < 2 ^ 64 := by unfold uint.nat; word
      have := varintSize_le_of_lt128 9 (uint.nat y) (Nat.lt_of_lt_of_le h1 (by decide))
      omega
  have hb := ttlKeys_bytesRepSize_le kss hk
  unfold ttlKeysSmall at hk
  have hh : EtcdPb.hdrSize hd ≤ 55 := by
    unfold EtcdPb.hdrSize
    rw [hu, List.length_nil]
    have := hv hd.clusterId; have := hv hd.memberId; have := hv hd.revision
    have := hv hd.raftTerm; have := hv hd.leaderId
    omega
  have h1 : varintSize (EtcdPb.hdrSize hd) ≤ 0 + 1 :=
    varintSize_le_of_lt128 0 _ (by rw [show (128 : Nat) ^ (0 + 1) = 128 from rfl]; omega)
  have hA : EtcdPb.leaseTTLRespSize ⟨some hd, i, x, t, kss, []⟩ ≤ 2 ^ 40 + 100 := by
    unfold EtcdPb.leaseTTLRespSize
    simp only [Option.map_some, EtcdPb.optLenSize, List.length_nil, Nat.add_zero]
    have := hv i; have := hv x; have := hv t
    omega
  have hA' : varintSize (EtcdPb.leaseTTLRespSize ⟨some hd, i, x, t, kss, []⟩) ≤ 5 + 1 :=
    varintSize_le_of_lt128 5 _ (by rw [show (128 : Nat) ^ (5 + 1) = 4398046511104 from rfl]; omega)
  unfold EtcdPb.leaseIntRespSize
  simp only [Option.map_some, EtcdPb.optLenSize, List.length_nil, Nat.add_zero]
  omega

/-- `EtcdPb.leaseTTLRespOwnC_freeze` at the predicates' own names. -/
theorem leasehttp.ttlOwnC_freeze (l : Loc) (c : EtcdPb.LeaseTTLRespC) (E : CoPset) :
    EtcdPb.leaseTTLRespOwnC (GF := GF) l c ⊢ |={E}=> EtcdPb.leaseTTLRespRoC l c :=
  EtcdPb.leaseTTLRespOwnC_freeze l c E

/-- **`leaseTimeToLiveAsPrimary`'s response, frozen** (its success post: the response owned with no unknown
fields, its header owned with none, its keys owned within `ttlKeysSmall`): a frozen `LeaseTimeToLiveResponse`
with its header set, whose internal response encodes below `proto.Marshal`'s `2 ^ 48`. -/
theorem leasehttp.ttlPrimaryResp_freeze (resp : Loc)
    (x : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse) (E : CoPset) :
    (resp ↦ x ∗
      (∃ hv : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader, x.Header' ↦ hv ∗
        hv.unknownFields' ↦* ([] : List w8)) ∗
      x.unknownFields' ↦* ([] : List w8) ∗
      (∃ (kbs : List GoSlice) (kss : List (List w8)), x.Keys' ↦* kbs ∗
        ([∗list] kb;k ∈ kbs;kss, kb ↦* k) ∗ ⌜ttlKeysSmall kss⌝) : IProp GF) ⊢
      |={E}=> ∃ c : EtcdPb.LeaseTTLRespC, EtcdPb.leaseTTLRespRoC resp c ∗
        ⌜(∃ hd, c.header = some hd) ∧ EtcdPb.leaseIntRespSize ⟨some c, []⟩ < 2 ^ 48⌝ := by
  iintro ⟨Hl, ⟨%hv, Hh, Huh⟩, Hu, ⟨%kbs, %kss, Hkbs, Hks, %Hsm⟩⟩
  imod leasehttp.hdrOwn_freeze x.Header' hv [] (ufWire_nil _) E $$ [Hh Huh] with #Hhr
  · iframe
  imod leasehttp.keysOwn2_freeze E kbs kss $$ Hks with #Hkz
  ihave Ho := EtcdPb.leaseTTLRespOwnC_intro resp x
    (some ⟨hv.ClusterId', hv.MemberId', hv.Revision', hv.RaftTerm', hv.LeaderId', []⟩) kbs kss
    (DFrac.own 1) (DFrac.own 1) [] (ufWire_nil _) $$ [Hl Hkbs Hu]
  · iframe Hl Hkbs Hu Hkz
    simp only [EtcdPb.optHdr]
    iexact Hhr
  imod leasehttp.ttlOwnC_freeze resp _ E $$ Ho with #Hro
  imodintro
  iexists _
  iframe Hro
  ipureintro
  exact ⟨⟨_, rfl⟩, leasehttp.intRespK_size _ _ _ _ _ rfl Hsm⟩

end defs

end EtcdGrove
end Perennial
