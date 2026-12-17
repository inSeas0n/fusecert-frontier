/-
  EmitGoldenVectors.lean — Executable Pure-Init Lean 4.37.0 golden-vector emitter
  (arXiv:2610.08144 semantic-fidelity guard: Lean 4.37.0 ↔ Python/Z3 ↔ C++20/AVX-512).
  Writes `artifacts/golden_vectors.json` and `artifacts/golden_vectors.json.sha256`
  using an embedded FIPS 180-4 SHA-256 implementation over `ByteArray`.
-/
import FuseCert

namespace FuseCertGolden

open FuseCert

/-! ### Embedded Pure-Init FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexDigit (n : UInt8) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u32ToHex (x : UInt32) : String :=
  let nibbles : List UInt32 := [28, 24, 20, 16, 12, 8, 4, 0]
  String.ofList (nibbles.map (fun s => hexDigit (((x >>> s) &&& 0xf).toUInt8)))

private def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut padded := msg.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    padded := padded.push (((bitLen >>> shift) &&& 0xff).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let nBlocks := padded.size / 64
  for blk in [0:nBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Formatting Helpers -/

private def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def boolToBit (b : Bool) : Nat := if b then 1 else 0

private def boolListBitsJson (xs : List Bool) : String :=
  natListJson (xs.map boolToBit)

private def streamOpIntJson : StreamOp Int → String
  | .add x => s!"\{\"op\": \"add\", \"val\": {x}}"
  | .del x => s!"\{\"op\": \"del\", \"val\": {x}}"

private def streamOpNatJson : StreamOp Nat → String
  | .add x => s!"\{\"op\": \"add\", \"val\": {x}}"
  | .del x => s!"\{\"op\": \"del\", \"val\": {x}}"

private def emitDisjointCase (name : String) (sa0 sb0 : Nat) (xs : List Nat) : String :=
  let seqRes := seqRun (liftLeft goldenDisjointStageA) (liftRight goldenDisjointStageB) (sa0, sb0) xs
  let fusRes := fusedRun (liftLeft goldenDisjointStageA) (liftRight goldenDisjointStageB) (sa0, sb0) xs
  let parity := seqRes == fusRes
  "    {\n" ++
  s!"      \"name\": \"{name}\",\n" ++
  s!"      \"sa0\": {sa0},\n" ++
  s!"      \"sb0\": {sb0},\n" ++
  s!"      \"inputs\": {natListJson xs},\n" ++
  s!"      \"seq_sa\": {seqRes.1.1},\n" ++
  s!"      \"seq_sb\": {seqRes.1.2},\n" ++
  s!"      \"seq_out\": {natListJson seqRes.2},\n" ++
  s!"      \"fused_sa\": {fusRes.1.1},\n" ++
  s!"      \"fused_sb\": {fusRes.1.2},\n" ++
  s!"      \"fused_out\": {natListJson fusRes.2},\n" ++
  s!"      \"parity\": {parity}\n" ++
  "    }"

private def emitGroupCase (name : String) (ops : List (StreamOp Int)) : String :=
  let st := groupFold.out (evalFold groupFold groupFold.init ops)
  let opsJson := "[" ++ String.intercalate ", " (ops.map streamOpIntJson) ++ "]"
  "    {\n" ++
  s!"      \"name\": \"{name}\",\n" ++
  s!"      \"ops\": {opsJson},\n" ++
  s!"      \"sum\": {st.sum},\n" ++
  s!"      \"count\": {st.count},\n" ++
  s!"      \"sum_sq\": {st.sumSq}\n" ++
  "    }"

private def emitRelTagCase (name : String) (ops : List (StreamOp Nat)) : String :=
  let res := relTagFold.out (evalFold relTagFold relTagFold.init ops)
  let opsJson := "[" ++ String.intercalate ", " (ops.map streamOpNatJson) ++ "]"
  "    {\n" ++
  s!"      \"name\": \"{name}\",\n" ++
  s!"      \"ops\": {opsJson},\n" ++
  s!"      \"count\": {res.1},\n" ++
  s!"      \"valid\": {res.2}\n" ++
  "    }"

private def emitDredRelColCase (name : String) (rel : UInt16) (col : UInt8) (cid : UInt32) : String :=
  let packed := dredPackRelColKey rel col cid
  let (ur, uc, ud) := dredUnpackRelColKey packed
  "    {\n" ++
  s!"      \"name\": \"{name}\",\n" ++
  s!"      \"rel\": {rel.toNat},\n" ++
  s!"      \"col\": {col.toNat},\n" ++
  s!"      \"cid\": {cid.toNat},\n" ++
  s!"      \"packed\": {packed.toNat},\n" ++
  s!"      \"unpacked_rel\": {ur.toNat},\n" ++
  s!"      \"unpacked_col\": {uc.toNat},\n" ++
  s!"      \"unpacked_cid\": {ud.toNat}\n" ++
  "    }"

private def emitDredRelArityCase (name : String) (rel : UInt16) (arity : UInt8) : String :=
  let packed := dredPackRelArity rel arity
  let (ur, ua) := dredUnpackRelArity packed
  "    {\n" ++
  s!"      \"name\": \"{name}\",\n" ++
  s!"      \"rel\": {rel.toNat},\n" ++
  s!"      \"arity\": {arity.toNat},\n" ++
  s!"      \"packed\": {packed.toNat},\n" ++
  s!"      \"unpacked_rel\": {ur.toNat},\n" ++
  s!"      \"unpacked_arity\": {ua.toNat}\n" ++
  "    }"

private def buildGoldenJson : String :=
  let fc1Cases := String.intercalate ",\n" [
    emitDisjointCase "disjoint_empty" 3 5 [],
    emitDisjointCase "disjoint_short" 1 2 [3, 7, 11, 4],
    emitDisjointCase "disjoint_wrap16" 15 14 [15, 1, 9, 12, 0, 8, 6, 13]
  ]
  let gibSeq := seqRun gibbonsStage gibbonsStage true [true, false]
  let gibFus := fusedRun gibbonsStage gibbonsStage true [true, false]
  let t4Seq := seqRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
    ⟨0, by decide⟩ [(), ()]
  let t4Fus := fusedRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
    ⟨0, by decide⟩ [(), ()]
  let groupCases := String.intercalate ",\n" [
    emitGroupCase "group_golden_trace" goldenGroupTrace,
    emitGroupCase "group_full_cancel" [.add 42, .add (-17), .del 42, .del (-17)],
    emitGroupCase "group_multi_retract" [.add 100, .add (-50), .add 25, .add (-50), .del (-50), .add 7]
  ]
  let relTagCases := String.intercalate ",\n" [
    emitRelTagCase "reltag_0_1_2_1_0" [.add 11, .add 22, .del 11, .del 22],
    emitRelTagCase "reltag_overflow_retain" [.add 5, .add 9, .add 13, .del 9]
  ]
  let maxBeforeA := listMax [0, 2]
  let maxBeforeB := listMax [1, 2]
  let maxAfterA := listMax (listRemoveOne 2 [0, 2])
  let maxAfterB := listMax (listRemoveOne 2 [1, 2])
  let dredRelColCases := String.intercalate ",\n" [
    emitDredRelColCase "relcol_deadbeef" 4660 171 3735928559,
    emitDredRelColCase "relcol_zero" 0 0 0,
    emitDredRelColCase "relcol_max" 65535 255 4294967295,
    emitDredRelColCase "relcol_mid" 1025 3 987654321
  ]
  let dredRelArityCases := String.intercalate ",\n" [
    emitDredRelArityCase "relarity_sample" 1025 4,
    emitDredRelArityCase "relarity_max" 65535 255
  ]
  let bad1 := badPackRelColKeyU32 3204448256 0 0
  let bad2 := badPackRelColKeyU32 1073741824 0 0
  let b4s1 := bug4Interface.write bug4Interface.init ⟨1, by decide⟩ true
  let b4s2 := bug4Interface.write b4s1 ⟨0, by decide⟩ true
  let b4r0 := boolToBit (bug4Interface.read b4s2 ⟨0, by decide⟩)
  let b4r1 := boolToBit (bug4Interface.read b4s2 ⟨1, by decide⟩)
  let idealRec := runRecordWrites (fun _ : Fin 4 => false)
    [(⟨0, by decide⟩, true), (⟨2, by decide⟩, true), (⟨0, by decide⟩, false), (⟨3, by decide⟩, true)]
  let idealBits := [idealRec ⟨0, by decide⟩, idealRec ⟨1, by decide⟩,
                    idealRec ⟨2, by decide⟩, idealRec ⟨3, by decide⟩]
  let shaSelf := sha256Hex ("fusecert-v1.0.0".toUTF8)
  "{\n" ++
  "  \"schema_version\": \"fusecert-golden-v1\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  "  \"fc1_disjoint_cases\": [\n" ++ fc1Cases ++ "\n  ],\n" ++
  "  \"fc1_bug1a_gibbons\": {\n" ++
  "    \"s0\": 1,\n" ++
  "    \"inputs\": [1, 0],\n" ++
  s!"    \"seq_state\": {boolToBit gibSeq.1},\n" ++
  s!"    \"seq_out\": {boolListBitsJson gibSeq.2},\n" ++
  s!"    \"fused_state\": {boolToBit gibFus.1},\n" ++
  s!"    \"fused_out\": {boolListBitsJson gibFus.2},\n" ++
  s!"    \"fuses\": {gibSeq == gibFus}\n" ++
  "  },\n" ++
  "  \"fc1_bug1b_triple4\": {\n" ++
  "    \"s0\": 0,\n" ++
  "    \"length\": 2,\n" ++
  s!"    \"seq_state\": {t4Seq.1.val},\n" ++
  s!"    \"fused_state\": {t4Fus.1.val},\n" ++
  s!"    \"fuses\": {t4Seq.1 == t4Fus.1}\n" ++
  "  },\n" ++
  "  \"fc2_group_fold_cases\": [\n" ++ groupCases ++ "\n  ],\n" ++
  "  \"fc2_reltag_cases\": [\n" ++ relTagCases ++ "\n  ],\n" ++
  "  \"fc2_bug2_max_info_loss\": {\n" ++
  "    \"bag_a\": [0, 2],\n" ++
  "    \"bag_b\": [1, 2],\n" ++
  s!"    \"max_before_a\": {maxBeforeA},\n" ++
  s!"    \"max_before_b\": {maxBeforeB},\n" ++
  s!"    \"max_after_del2_a\": {maxAfterA},\n" ++
  s!"    \"max_after_del2_b\": {maxAfterB}\n" ++
  "  },\n" ++
  "  \"fc3_dred_pack_cases\": [\n" ++ dredRelColCases ++ "\n  ],\n" ++
  "  \"fc3_dred_relarity_cases\": [\n" ++ dredRelArityCases ++ "\n  ],\n" ++
  "  \"fc3_bug3_u32_collision\": {\n" ++
  "    \"rel1\": 3204448256,\n" ++
  "    \"rel2\": 1073741824,\n" ++
  "    \"col\": 0,\n" ++
  "    \"cid\": 0,\n" ++
  s!"    \"packed1\": {bad1.toNat},\n" ++
  s!"    \"packed2\": {bad2.toNat}\n" ++
  "  },\n" ++
  "  \"fc4_rw_ideal_trace\": {\n" ++
  "    \"m\": 4,\n" ++
  "    \"writes\": [[0, 1], [2, 1], [0, 0], [3, 1]],\n" ++
  s!"    \"final_reads\": {boolListBitsJson idealBits}\n" ++
  "  },\n" ++
  "  \"fc4_bug4_depth_bomb\": {\n" ++
  "    \"depth1_all_pass\": true,\n" ++
  s!"    \"depth2_state\": [{boolToBit b4s2.1}, {boolToBit b4s2.2}],\n" ++
  s!"    \"depth2_read0\": {b4r0},\n" ++
  s!"    \"depth2_read1\": {b4r1},\n" ++
  "    \"expected_raw0\": 1\n" ++
  "  },\n" ++
  "  \"sha256_self_test\": {\n" ++
  "    \"input\": \"fusecert-v1.0.0\",\n" ++
  s!"    \"digest\": \"{shaSelf}\"\n" ++
  "  }\n" ++
  "}\n"

end FuseCertGolden

def main : IO Unit := do
  let artDir : System.FilePath :=
    if (← System.FilePath.pathExists "artifacts") then "artifacts" else "../artifacts"
  IO.FS.createDirAll artDir
  let jsonPath := artDir / "golden_vectors.json"
  let shaPath := artDir / "golden_vectors.json.sha256"
  let payload := FuseCertGolden.buildGoldenJson
  IO.FS.writeFile jsonPath payload
  let digest := FuseCertGolden.sha256Hex payload.toUTF8
  IO.FS.writeFile shaPath s!"{digest}  golden_vectors.json\n"
  IO.println s!"Wrote {jsonPath} ({payload.toUTF8.size} bytes, sha256={digest})"
