-- Mechanically extracted from pure Alien by alien-lean (Lean 4 Init only)
namespace ContractsDemo

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive AVal where
  | nil : AVal
  | int : Int -> AVal
  | float : UInt64 -> AVal
  | str : List UInt8 -> AVal
  | sym : String -> AVal
  | pair : AVal -> AVal -> AVal
  | vec : List AVal -> AVal
  | rawStruct : Nat -> String -> List AVal -> AVal
  | i64vec : List Int -> AVal
  | f64vec : List UInt64 -> AVal
  | f32vec : List UInt32 -> AVal
  | i32vec : List Int -> AVal
  | u8vec : List Int -> AVal
  | map : List (AVal × AVal) -> AVal
  | err : String -> AVal
  | strbuf : List UInt8 -> AVal
  | slice : List UInt8 -> Nat -> Nat -> AVal
  deriving Repr, BEq

-- Alien strings are byte strings: source text enters as its exact UTF-8 bytes.
@[simp] def aUtf8 (s : String) : List UInt8 := s.toUTF8.toList
-- A UTF-8 reading of a byte string; none for bytes that are not UTF-8 (their text form stays unmodelled).
def aDecodeUtf8 (bs : List UInt8) : Option String := String.fromUTF8? (ByteArray.mk bs.toArray)
mutual
def decAVal : (a b : AVal) -> Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .int a, .int b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .float a, .float b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .str a, .str b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .sym a, .sym b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .pair a1 a2, .pair b1 b2 =>
    match decAVal a1 b1, decAVal a2 b2 with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | .vec xs, .vec ys =>
    match decAValList xs ys with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .rawStruct k1 t1 xs, .rawStruct k2 t2 ys =>
    if hk : k1 = k2 then
      if ht : t1 = t2 then
        match decAValList xs ys with
        | isTrue h => isTrue (by subst hk; subst ht; subst h; rfl)
        | isFalse h => isFalse (by intro he; cases he; exact h rfl)
      else isFalse (by intro he; cases he; exact ht rfl)
    else isFalse (by intro he; cases he; exact hk rfl)
  | .i64vec xs, .i64vec ys => if h : xs = ys then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .f64vec xs, .f64vec ys => if h : xs = ys then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .f32vec xs, .f32vec ys => if h : xs = ys then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .i32vec xs, .i32vec ys => if h : xs = ys then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .u8vec xs, .u8vec ys => if h : xs = ys then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .map xs, .map ys =>
    match decAValPairs xs ys with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .err a, .err b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .strbuf a, .strbuf b => if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .slice a1 a2 a3, .slice b1 b2 b3 => if h1 : a1 = b1 then if h2 : a2 = b2 then if h3 : a3 = b3 then isTrue (by subst h1; subst h2; subst h3; rfl) else isFalse (by intro he; cases he; exact h3 rfl) else isFalse (by intro he; cases he; exact h2 rfl) else isFalse (by intro he; cases he; exact h1 rfl)
  | .nil, .int _ => isFalse (by intro h; cases h)
  | .nil, .float _ => isFalse (by intro h; cases h)
  | .nil, .str _ => isFalse (by intro h; cases h)
  | .nil, .sym _ => isFalse (by intro h; cases h)
  | .nil, .pair _ _ => isFalse (by intro h; cases h)
  | .nil, .vec _ => isFalse (by intro h; cases h)
  | .nil, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .nil, .i64vec _ => isFalse (by intro h; cases h)
  | .nil, .f64vec _ => isFalse (by intro h; cases h)
  | .nil, .f32vec _ => isFalse (by intro h; cases h)
  | .nil, .i32vec _ => isFalse (by intro h; cases h)
  | .nil, .u8vec _ => isFalse (by intro h; cases h)
  | .nil, .map _ => isFalse (by intro h; cases h)
  | .nil, .err _ => isFalse (by intro h; cases h)
  | .nil, .strbuf _ => isFalse (by intro h; cases h)
  | .nil, .slice _ _ _ => isFalse (by intro h; cases h)
  | .int _, .nil => isFalse (by intro h; cases h)
  | .int _, .float _ => isFalse (by intro h; cases h)
  | .int _, .str _ => isFalse (by intro h; cases h)
  | .int _, .sym _ => isFalse (by intro h; cases h)
  | .int _, .pair _ _ => isFalse (by intro h; cases h)
  | .int _, .vec _ => isFalse (by intro h; cases h)
  | .int _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .int _, .i64vec _ => isFalse (by intro h; cases h)
  | .int _, .f64vec _ => isFalse (by intro h; cases h)
  | .int _, .f32vec _ => isFalse (by intro h; cases h)
  | .int _, .i32vec _ => isFalse (by intro h; cases h)
  | .int _, .u8vec _ => isFalse (by intro h; cases h)
  | .int _, .map _ => isFalse (by intro h; cases h)
  | .int _, .err _ => isFalse (by intro h; cases h)
  | .int _, .strbuf _ => isFalse (by intro h; cases h)
  | .int _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .float _, .nil => isFalse (by intro h; cases h)
  | .float _, .int _ => isFalse (by intro h; cases h)
  | .float _, .str _ => isFalse (by intro h; cases h)
  | .float _, .sym _ => isFalse (by intro h; cases h)
  | .float _, .pair _ _ => isFalse (by intro h; cases h)
  | .float _, .vec _ => isFalse (by intro h; cases h)
  | .float _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .float _, .i64vec _ => isFalse (by intro h; cases h)
  | .float _, .f64vec _ => isFalse (by intro h; cases h)
  | .float _, .f32vec _ => isFalse (by intro h; cases h)
  | .float _, .i32vec _ => isFalse (by intro h; cases h)
  | .float _, .u8vec _ => isFalse (by intro h; cases h)
  | .float _, .map _ => isFalse (by intro h; cases h)
  | .float _, .err _ => isFalse (by intro h; cases h)
  | .float _, .strbuf _ => isFalse (by intro h; cases h)
  | .float _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .str _, .nil => isFalse (by intro h; cases h)
  | .str _, .int _ => isFalse (by intro h; cases h)
  | .str _, .float _ => isFalse (by intro h; cases h)
  | .str _, .sym _ => isFalse (by intro h; cases h)
  | .str _, .pair _ _ => isFalse (by intro h; cases h)
  | .str _, .vec _ => isFalse (by intro h; cases h)
  | .str _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .str _, .i64vec _ => isFalse (by intro h; cases h)
  | .str _, .f64vec _ => isFalse (by intro h; cases h)
  | .str _, .f32vec _ => isFalse (by intro h; cases h)
  | .str _, .i32vec _ => isFalse (by intro h; cases h)
  | .str _, .u8vec _ => isFalse (by intro h; cases h)
  | .str _, .map _ => isFalse (by intro h; cases h)
  | .str _, .err _ => isFalse (by intro h; cases h)
  | .str _, .strbuf _ => isFalse (by intro h; cases h)
  | .str _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .sym _, .nil => isFalse (by intro h; cases h)
  | .sym _, .int _ => isFalse (by intro h; cases h)
  | .sym _, .float _ => isFalse (by intro h; cases h)
  | .sym _, .str _ => isFalse (by intro h; cases h)
  | .sym _, .pair _ _ => isFalse (by intro h; cases h)
  | .sym _, .vec _ => isFalse (by intro h; cases h)
  | .sym _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .sym _, .i64vec _ => isFalse (by intro h; cases h)
  | .sym _, .f64vec _ => isFalse (by intro h; cases h)
  | .sym _, .f32vec _ => isFalse (by intro h; cases h)
  | .sym _, .i32vec _ => isFalse (by intro h; cases h)
  | .sym _, .u8vec _ => isFalse (by intro h; cases h)
  | .sym _, .map _ => isFalse (by intro h; cases h)
  | .sym _, .err _ => isFalse (by intro h; cases h)
  | .sym _, .strbuf _ => isFalse (by intro h; cases h)
  | .sym _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .pair _ _, .nil => isFalse (by intro h; cases h)
  | .pair _ _, .int _ => isFalse (by intro h; cases h)
  | .pair _ _, .float _ => isFalse (by intro h; cases h)
  | .pair _ _, .str _ => isFalse (by intro h; cases h)
  | .pair _ _, .sym _ => isFalse (by intro h; cases h)
  | .pair _ _, .vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .pair _ _, .i64vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .f64vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .f32vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .i32vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .u8vec _ => isFalse (by intro h; cases h)
  | .pair _ _, .map _ => isFalse (by intro h; cases h)
  | .pair _ _, .err _ => isFalse (by intro h; cases h)
  | .pair _ _, .strbuf _ => isFalse (by intro h; cases h)
  | .pair _ _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .vec _, .nil => isFalse (by intro h; cases h)
  | .vec _, .int _ => isFalse (by intro h; cases h)
  | .vec _, .float _ => isFalse (by intro h; cases h)
  | .vec _, .str _ => isFalse (by intro h; cases h)
  | .vec _, .sym _ => isFalse (by intro h; cases h)
  | .vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .vec _, .i64vec _ => isFalse (by intro h; cases h)
  | .vec _, .f64vec _ => isFalse (by intro h; cases h)
  | .vec _, .f32vec _ => isFalse (by intro h; cases h)
  | .vec _, .i32vec _ => isFalse (by intro h; cases h)
  | .vec _, .u8vec _ => isFalse (by intro h; cases h)
  | .vec _, .map _ => isFalse (by intro h; cases h)
  | .vec _, .err _ => isFalse (by intro h; cases h)
  | .vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .nil => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .int _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .float _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .str _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .sym _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .pair _ _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .i64vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .f64vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .f32vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .i32vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .u8vec _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .map _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .err _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .strbuf _ => isFalse (by intro h; cases h)
  | .rawStruct _ _ _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .i64vec _, .nil => isFalse (by intro h; cases h)
  | .i64vec _, .int _ => isFalse (by intro h; cases h)
  | .i64vec _, .float _ => isFalse (by intro h; cases h)
  | .i64vec _, .str _ => isFalse (by intro h; cases h)
  | .i64vec _, .sym _ => isFalse (by intro h; cases h)
  | .i64vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .i64vec _, .vec _ => isFalse (by intro h; cases h)
  | .i64vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .i64vec _, .f64vec _ => isFalse (by intro h; cases h)
  | .i64vec _, .f32vec _ => isFalse (by intro h; cases h)
  | .i64vec _, .i32vec _ => isFalse (by intro h; cases h)
  | .i64vec _, .u8vec _ => isFalse (by intro h; cases h)
  | .i64vec _, .map _ => isFalse (by intro h; cases h)
  | .i64vec _, .err _ => isFalse (by intro h; cases h)
  | .i64vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .i64vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .f64vec _, .nil => isFalse (by intro h; cases h)
  | .f64vec _, .int _ => isFalse (by intro h; cases h)
  | .f64vec _, .float _ => isFalse (by intro h; cases h)
  | .f64vec _, .str _ => isFalse (by intro h; cases h)
  | .f64vec _, .sym _ => isFalse (by intro h; cases h)
  | .f64vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .f64vec _, .vec _ => isFalse (by intro h; cases h)
  | .f64vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .f64vec _, .i64vec _ => isFalse (by intro h; cases h)
  | .f64vec _, .f32vec _ => isFalse (by intro h; cases h)
  | .f64vec _, .i32vec _ => isFalse (by intro h; cases h)
  | .f64vec _, .u8vec _ => isFalse (by intro h; cases h)
  | .f64vec _, .map _ => isFalse (by intro h; cases h)
  | .f64vec _, .err _ => isFalse (by intro h; cases h)
  | .f64vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .f64vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .f32vec _, .nil => isFalse (by intro h; cases h)
  | .f32vec _, .int _ => isFalse (by intro h; cases h)
  | .f32vec _, .float _ => isFalse (by intro h; cases h)
  | .f32vec _, .str _ => isFalse (by intro h; cases h)
  | .f32vec _, .sym _ => isFalse (by intro h; cases h)
  | .f32vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .f32vec _, .vec _ => isFalse (by intro h; cases h)
  | .f32vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .f32vec _, .i64vec _ => isFalse (by intro h; cases h)
  | .f32vec _, .f64vec _ => isFalse (by intro h; cases h)
  | .f32vec _, .i32vec _ => isFalse (by intro h; cases h)
  | .f32vec _, .u8vec _ => isFalse (by intro h; cases h)
  | .f32vec _, .map _ => isFalse (by intro h; cases h)
  | .f32vec _, .err _ => isFalse (by intro h; cases h)
  | .f32vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .f32vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .i32vec _, .nil => isFalse (by intro h; cases h)
  | .i32vec _, .int _ => isFalse (by intro h; cases h)
  | .i32vec _, .float _ => isFalse (by intro h; cases h)
  | .i32vec _, .str _ => isFalse (by intro h; cases h)
  | .i32vec _, .sym _ => isFalse (by intro h; cases h)
  | .i32vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .i32vec _, .vec _ => isFalse (by intro h; cases h)
  | .i32vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .i32vec _, .i64vec _ => isFalse (by intro h; cases h)
  | .i32vec _, .f64vec _ => isFalse (by intro h; cases h)
  | .i32vec _, .f32vec _ => isFalse (by intro h; cases h)
  | .i32vec _, .u8vec _ => isFalse (by intro h; cases h)
  | .i32vec _, .map _ => isFalse (by intro h; cases h)
  | .i32vec _, .err _ => isFalse (by intro h; cases h)
  | .i32vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .i32vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .u8vec _, .nil => isFalse (by intro h; cases h)
  | .u8vec _, .int _ => isFalse (by intro h; cases h)
  | .u8vec _, .float _ => isFalse (by intro h; cases h)
  | .u8vec _, .str _ => isFalse (by intro h; cases h)
  | .u8vec _, .sym _ => isFalse (by intro h; cases h)
  | .u8vec _, .pair _ _ => isFalse (by intro h; cases h)
  | .u8vec _, .vec _ => isFalse (by intro h; cases h)
  | .u8vec _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .u8vec _, .i64vec _ => isFalse (by intro h; cases h)
  | .u8vec _, .f64vec _ => isFalse (by intro h; cases h)
  | .u8vec _, .f32vec _ => isFalse (by intro h; cases h)
  | .u8vec _, .i32vec _ => isFalse (by intro h; cases h)
  | .u8vec _, .map _ => isFalse (by intro h; cases h)
  | .u8vec _, .err _ => isFalse (by intro h; cases h)
  | .u8vec _, .strbuf _ => isFalse (by intro h; cases h)
  | .u8vec _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .map _, .nil => isFalse (by intro h; cases h)
  | .map _, .int _ => isFalse (by intro h; cases h)
  | .map _, .float _ => isFalse (by intro h; cases h)
  | .map _, .str _ => isFalse (by intro h; cases h)
  | .map _, .sym _ => isFalse (by intro h; cases h)
  | .map _, .pair _ _ => isFalse (by intro h; cases h)
  | .map _, .vec _ => isFalse (by intro h; cases h)
  | .map _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .map _, .i64vec _ => isFalse (by intro h; cases h)
  | .map _, .f64vec _ => isFalse (by intro h; cases h)
  | .map _, .f32vec _ => isFalse (by intro h; cases h)
  | .map _, .i32vec _ => isFalse (by intro h; cases h)
  | .map _, .u8vec _ => isFalse (by intro h; cases h)
  | .map _, .err _ => isFalse (by intro h; cases h)
  | .map _, .strbuf _ => isFalse (by intro h; cases h)
  | .map _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .err _, .nil => isFalse (by intro h; cases h)
  | .err _, .int _ => isFalse (by intro h; cases h)
  | .err _, .float _ => isFalse (by intro h; cases h)
  | .err _, .str _ => isFalse (by intro h; cases h)
  | .err _, .sym _ => isFalse (by intro h; cases h)
  | .err _, .pair _ _ => isFalse (by intro h; cases h)
  | .err _, .vec _ => isFalse (by intro h; cases h)
  | .err _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .err _, .i64vec _ => isFalse (by intro h; cases h)
  | .err _, .f64vec _ => isFalse (by intro h; cases h)
  | .err _, .f32vec _ => isFalse (by intro h; cases h)
  | .err _, .i32vec _ => isFalse (by intro h; cases h)
  | .err _, .u8vec _ => isFalse (by intro h; cases h)
  | .err _, .map _ => isFalse (by intro h; cases h)
  | .err _, .strbuf _ => isFalse (by intro h; cases h)
  | .err _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .strbuf _, .nil => isFalse (by intro h; cases h)
  | .strbuf _, .int _ => isFalse (by intro h; cases h)
  | .strbuf _, .float _ => isFalse (by intro h; cases h)
  | .strbuf _, .str _ => isFalse (by intro h; cases h)
  | .strbuf _, .sym _ => isFalse (by intro h; cases h)
  | .strbuf _, .pair _ _ => isFalse (by intro h; cases h)
  | .strbuf _, .vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .strbuf _, .i64vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .f64vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .f32vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .i32vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .u8vec _ => isFalse (by intro h; cases h)
  | .strbuf _, .map _ => isFalse (by intro h; cases h)
  | .strbuf _, .err _ => isFalse (by intro h; cases h)
  | .strbuf _, .slice _ _ _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .nil => isFalse (by intro h; cases h)
  | .slice _ _ _, .int _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .float _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .str _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .sym _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .pair _ _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .rawStruct _ _ _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .i64vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .f64vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .f32vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .i32vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .u8vec _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .map _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .err _ => isFalse (by intro h; cases h)
  | .slice _ _ _, .strbuf _ => isFalse (by intro h; cases h)
def decAValList : (xs ys : List AVal) -> Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match decAVal x y, decAValList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro he; cases he; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro he; cases he; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
def decAValPairs : (xs ys : List (AVal × AVal)) -> Decidable (xs = ys)
  | [], [] => isTrue rfl
  | (k1, v1) :: xs, (k2, v2) :: ys =>
    match decAVal k1 k2, decAVal v1 v2, decAValPairs xs ys with
    | isTrue hk, isTrue hv, isTrue hr => isTrue (by subst hk; subst hv; subst hr; rfl)
    | isFalse hk, _, _ => isFalse (by intro he; cases he; exact hk rfl)
    | _, isFalse hv, _ => isFalse (by intro he; cases he; exact hv rfl)
    | _, _, isFalse hr => isFalse (by intro he; cases he; exact hr rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq AVal := decAVal

instance : Inhabited AVal := ⟨AVal.nil⟩
-- Unspecified operations take an explicit interpretation, with no global instance or default result.
class AValModel where
  unmodelled : String -> AVal -> AVal
  isPid : AVal -> Bool
  isUnmodelledTag : String -> AVal -> Bool

variable [AValModel]

def aUnmodelled (tag : String) (v : AVal) : AVal := AValModel.unmodelled tag v

-- Arithmetic over two UNVALIDATED ints could operate on floats at runtime; leave its result unspecified.
def aUtdInt (op : String) (a b : Int) : Int :=
  match aUnmodelled op (AVal.pair (AVal.int a) (AVal.int b)) with
  | AVal.int n => n
  | _ => 0

abbrev aTrue : AVal := AVal.sym "t"
@[simp] def aBool (b : Bool) : AVal := if b then aTrue else AVal.nil
@[simp] def aTruth : AVal -> Bool | AVal.nil => false | _ => true
@[simp] def aIsErr : AVal -> Bool | AVal.err _ => true | _ => false
@[simp] theorem aTruth_aBool (b : Bool) : aTruth (aBool b) = b := by cases b <;> rfl

@[simp] def aAdd : AVal -> AVal -> AVal | AVal.int a, AVal.int b => AVal.int (a + b) | AVal.float a, AVal.float b => AVal.float (Float.ofBits a + Float.ofBits b).toBits | _, _ => AVal.err "type"
@[simp] def aSub : AVal -> AVal -> AVal | AVal.int a, AVal.int b => AVal.int (a - b) | AVal.float a, AVal.float b => AVal.float (Float.ofBits a - Float.ofBits b).toBits | _, _ => AVal.err "type"
@[simp] def aMul : AVal -> AVal -> AVal | AVal.int a, AVal.int b => AVal.int (a * b) | AVal.float a, AVal.float b => AVal.float (Float.ofBits a * Float.ofBits b).toBits | _, _ => AVal.err "type"
@[simp] def aDiv : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if b == 0 then AVal.err "div0" else AVal.int (Int.fdiv a b) | AVal.float a, AVal.float b => AVal.float (Float.ofBits a / Float.ofBits b).toBits | _, _ => AVal.err "type"
@[simp] def aMod : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if b == 0 then AVal.err "div0" else AVal.int (Int.fmod a b) | _, _ => AVal.err "type"
abbrev aFxModVal : Int := 2305843009213693952
abbrev aFxHalf   : Int := 1152921504606846976
@[simp] def aIsFix (n : Int) : Bool := decide (n >= -aFxHalf ∧ n < aFxHalf)
@[simp] def aFxWrap (n : Int) : Int :=
  let m := Int.emod n aFxModVal
  if m >= aFxHalf then m - aFxModVal else m
@[simp] def aFxAddInt (a b : Int) : Int := aFxWrap (aFxWrap a + aFxWrap b)
@[simp] def aFxSubInt (a b : Int) : Int := aFxWrap (aFxWrap a - aFxWrap b)
@[simp] def aFxMulInt (a b : Int) : Int := aFxWrap (aFxWrap a * aFxWrap b)
-- rt_b_fxmulhi: floor(a * b / 2^60) of the exact product, wrapped like fx* (only -2^60 * -2^60 wraps).
@[simp] def aFxMulHiInt (a b : Int) : Int := aFxWrap (Int.fdiv (aFxWrap a * aFxWrap b) aFxHalf)
@[simp] def aFxDivInt (a b : Int) : Int :=
  let b' := aFxWrap b
  if b' == 0 then 0 else aFxWrap (Int.fdiv (aFxWrap a) b')
theorem aFxWrap_of_bounds {n : Int} (h1 : -aFxHalf ≤ n) (h2 : n < aFxHalf) : aFxWrap n = n := by
  simp only [aFxWrap, aFxModVal, aFxHalf] at *
  by_cases hn : 0 ≤ n
  · have hm : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hn (by omega)
    rw [hm]; split <;> omega
  · have hm : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = Int.emod n 2305843009213693952 :=
        Int.add_emod_right n 2305843009213693952
      rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; split <;> omega
private theorem aFxWrap_bound_lo (n : Int) : -aFxHalf ≤ aFxWrap n := by
  simp only [aFxWrap, aFxModVal, aFxHalf]
  have h0 : 0 ≤ Int.emod n 2305843009213693952 := Int.emod_nonneg n (by omega)
  have h1 : Int.emod n 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos n (by omega)
  split <;> omega
private theorem aFxWrap_bound_hi (n : Int) : aFxWrap n < aFxHalf := by
  simp only [aFxWrap, aFxModVal, aFxHalf]
  have h0 : 0 ≤ Int.emod n 2305843009213693952 := Int.emod_nonneg n (by omega)
  have h1 : Int.emod n 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos n (by omega)
  split <;> omega
private theorem aFxWrap_idem (n : Int) : aFxWrap (aFxWrap n) = aFxWrap n :=
  aFxWrap_of_bounds (aFxWrap_bound_lo n) (aFxWrap_bound_hi n)
theorem aFxWrap_aFxAddInt (a b : Int) : aFxWrap (aFxAddInt a b) = aFxAddInt a b := aFxWrap_idem _
theorem aFxWrap_aFxSubInt (a b : Int) : aFxWrap (aFxSubInt a b) = aFxSubInt a b := aFxWrap_idem _
theorem aFxWrap_aFxMulInt (a b : Int) : aFxWrap (aFxMulInt a b) = aFxMulInt a b := aFxWrap_idem _
theorem aFxWrap_aFxDivInt (a b : Int) : aFxWrap (aFxDivInt a b) = aFxDivInt a b := by
  simp only [aFxDivInt]; split
  · exact aFxWrap_of_bounds (by simp only [aFxHalf]; omega) (by simp only [aFxHalf]; omega)
  · exact aFxWrap_idem _
theorem aFxMulInt_of_small {a b : Int} (ha0 : -1000000000 ≤ a) (ha1 : a ≤ 1000000000) (hb0 : -1000000000 ≤ b) (hb1 : b ≤ 1000000000) : aFxMulInt a b = a * b := by
  have hwa : aFxWrap a = a := aFxWrap_of_bounds (by simp only [aFxHalf]; omega) (by simp only [aFxHalf]; omega)
  have hwb : aFxWrap b = b := aFxWrap_of_bounds (by simp only [aFxHalf]; omega) (by simp only [aFxHalf]; omega)
  have h1 : 0 ≤ (1000000000 + a) * (1000000000 - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (1000000000 - a) * (1000000000 + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : (1000000000 + a) * (1000000000 - b) + (1000000000 - a) * (1000000000 + b) = 2000000000000000000 - 2 * (a * b) := by grind
  have h4 : 0 ≤ (1000000000 + a) * (1000000000 + b) := Int.mul_nonneg (by omega) (by omega)
  have h5 : 0 ≤ (1000000000 - a) * (1000000000 - b) := Int.mul_nonneg (by omega) (by omega)
  have h6 : (1000000000 + a) * (1000000000 + b) + (1000000000 - a) * (1000000000 - b) = 2000000000000000000 + 2 * (a * b) := by grind
  have hp1 : -aFxHalf ≤ a * b := by simp only [aFxHalf]; omega
  have hp2 : a * b < aFxHalf := by simp only [aFxHalf]; omega
  simp only [aFxMulInt, hwa, hwb, aFxWrap_of_bounds hp1 hp2]
@[simp] def aFxModInt (a b : Int) : Int :=
  let b' := aFxWrap b
  if b' == 0 then 0 else aFxWrap (Int.fmod (aFxWrap a) b')
@[simp] def aFxAndInt (a b : Int) : Int :=
  aFxWrap (Int.ofNat ((Int.emod a aFxModVal).toNat &&& (Int.emod b aFxModVal).toNat))
@[simp] def aFxOrInt (a b : Int) : Int :=
  aFxWrap (Int.ofNat ((Int.emod a aFxModVal).toNat ||| (Int.emod b aFxModVal).toNat))
@[simp] def aFxXorInt (a b : Int) : Int :=
  aFxWrap (Int.ofNat ((Int.emod a aFxModVal).toNat ^^^ (Int.emod b aFxModVal).toNat))
@[simp] def aFxShlInt (a b : Int) : Int :=
  let s := (Int.emod (aFxWrap b) 64).toNat
  aFxWrap (Int.ofNat ((Int.emod a aFxModVal).toNat <<< s))
@[simp] def aFxShrInt (a b : Int) : Int :=
  let s := (Int.emod (aFxWrap b) 64).toNat
  aFxWrap (Int.fdiv (aFxWrap a) ((2 : Int) ^ s))
@[simp] def aFxAdd : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxAddInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxSub : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxSubInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxMul : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxMulInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxMulHi : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxMulHiInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxDiv : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if !(aIsFix a && aIsFix b) then AVal.err "not-fixnum" else if b == 0 then AVal.err "div0" else AVal.int (aFxWrap (Int.fdiv a b)) | _, _ => AVal.err "not-fixnum"
@[simp] def aFxMod : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if !(aIsFix a && aIsFix b) then AVal.err "not-fixnum" else if b == 0 then AVal.err "div0" else AVal.int (aFxWrap (Int.fmod a b)) | _, _ => AVal.err "not-fixnum"
@[simp] def aFxAnd : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxAndInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxOr  : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxOrInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxXor : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxXorInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxShl : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxShlInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxShr : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then AVal.int (aFxShrInt a b) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxShlLit : AVal -> Int -> AVal | AVal.int a, k => if aIsFix a then AVal.int (aFxShlInt a k) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxShrLit : AVal -> Int -> AVal | AVal.int a, k => if aIsFix a then AVal.int (aFxShrInt a k) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aLt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide (a < b)) | AVal.float a, AVal.float b => aBool (Float.ofBits a < Float.ofBits b) | _, _ => AVal.err "type"
@[simp] def aGt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide (a > b)) | AVal.float a, AVal.float b => aBool (Float.ofBits b < Float.ofBits a) | _, _ => AVal.err "type"
@[simp] def aLe : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide (a <= b)) | _, _ => AVal.err "type"
@[simp] def aGe : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide (a >= b)) | _, _ => AVal.err "type"
@[simp] def aNumEq : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide (a = b)) | AVal.float a, AVal.float b => aBool (Float.ofBits a == Float.ofBits b) | _, _ => AVal.err "type"
@[simp] def aFxLt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a < b)) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxGt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a > b)) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxLe : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a <= b)) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxGe : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a >= b)) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aFxEq : AVal -> AVal -> AVal | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a = b)) else AVal.err "not-fixnum" | _, _ => AVal.err "not-fixnum"
@[simp] def aEq : AVal -> AVal -> AVal
  | AVal.nil, AVal.nil => aTrue
  | AVal.sym a, AVal.sym b => aBool (decide (a = b))
  | AVal.int a, AVal.int b => if aIsFix a && aIsFix b then aBool (decide (a = b)) else if aIsFix a || aIsFix b then AVal.nil else AVal.err "eq-bigint"
  | AVal.nil, _ | _, AVal.nil | AVal.sym _, _ | _, AVal.sym _ => AVal.nil
  | AVal.int a, _ => if aIsFix a then AVal.nil else AVal.err "eq-bigint"
  | _, AVal.int b => if aIsFix b then AVal.nil else AVal.err "eq-bigint"
  | _, _ => AVal.err "eq-heap"
@[simp] def aPairListAny (p : AVal × AVal -> Bool) : List (AVal × AVal) -> Bool
  | [] => false
  | hd :: tl => p hd || aPairListAny p tl
@[simp] def aPairListAll (p : AVal × AVal -> Bool) : List (AVal × AVal) -> Bool
  | [] => true
  | hd :: tl => p hd && aPairListAll p tl
@[simp] def aF64ListEq : List UInt64 -> List UInt64 -> Bool
  | [], [] => true
  | x :: xs, y :: ys => (Float.ofBits x == Float.ofBits y) && aF64ListEq xs ys
  | _, _ => false
@[simp] def aF32ListEq : List UInt32 -> List UInt32 -> Bool
  | [], [] => true
  | x :: xs, y :: ys => ((Float32.ofBits x).toFloat == (Float32.ofBits y).toFloat) && aF32ListEq xs ys
  | _, _ => false
mutual
@[simp] def aValEq : AVal -> AVal -> Bool
  | .nil, .nil => true
  | .int a, .int b => decide (a = b)
  | .float a, .float b => Float.ofBits a == Float.ofBits b
  | .str a, .str b => decide (a = b)
  | .sym a, .sym b => decide (a = b)
  | .pair a1 a2, .pair b1 b2 => aValEq a1 b1 && aValEq a2 b2
  | .vec xs, .vec ys => aValListEq xs ys
  | .rawStruct k1 t1 xs, .rawStruct k2 t2 ys => decide (k1 = k2 ∧ t1 = t2) && aValListEq xs ys
  | .rawStruct _ t xs, .vec (.sym t' :: ys) => decide (t = t') && aValListEq xs ys
  | .vec (.sym t' :: xs), .rawStruct _ t ys => decide (t' = t) && aValListEq xs ys
  | .i64vec xs, .i64vec ys => decide (xs = ys)
  | .f64vec xs, .f64vec ys => aF64ListEq xs ys
  | .f32vec xs, .f32vec ys => aF32ListEq xs ys
  | .i32vec xs, .i32vec ys => decide (xs = ys)
  | .u8vec xs, .u8vec ys => decide (xs = ys)
  | .map xs, .map ys => aMapFwdEq xs ys && aPairListAll (fun q => aMapMemEq xs q.1 q.2) ys
  | .err a, .err b => decide (a = b)
  | .slice b1 o1 n1, .slice b2 o2 n2 => decide ((b1.drop o1).take n1 = (b2.drop o2).take n2)
  | _, _ => false
@[simp] def aValListEq : List AVal -> List AVal -> Bool
  | [], [] => true
  | x :: xs, y :: ys => aValEq x y && aValListEq xs ys
  | _, _ => false
@[simp] def aMapFwdEq : List (AVal × AVal) -> List (AVal × AVal) -> Bool
  | [], _ => true
  | (k, v) :: rest, ys => aPairListAny (fun q => aValEq k q.1 && aValEq v q.2) ys && aMapFwdEq rest ys
@[simp] def aMapMemEq : List (AVal × AVal) -> AVal -> AVal -> Bool
  | [], _, _ => false
  | (k, v) :: rest, k', v' => (aValEq k k' && aValEq v v') || aMapMemEq rest k' v'
end
@[simp] def aF64IsNaN (b : UInt64) : Bool :=
  ((b &&& (0x7FF0000000000000 : UInt64)) == (0x7FF0000000000000 : UInt64)) &&
  ((b &&& (0x000FFFFFFFFFFFFF : UInt64)) != (0 : UInt64))
@[simp] def aF32IsNaN (b : UInt32) : Bool :=
  ((b &&& (0x7F800000 : UInt32)) == (0x7F800000 : UInt32)) &&
  ((b &&& (0x007FFFFF : UInt32)) != (0 : UInt32))
@[simp] def aF64ListHasNaN : List UInt64 -> Bool
  | [] => false
  | x :: xs => aF64IsNaN x || aF64ListHasNaN xs
@[simp] def aF32ListHasNaN : List UInt32 -> Bool
  | [] => false
  | x :: xs => aF32IsNaN x || aF32ListHasNaN xs
mutual
-- A builder is also opaque here: runtime `equal` on a strbuf is unspecified, so every comparison with one
-- (equal, case, assoc, member, map keys) stays model-dependent.
@[simp] def aHasNaN : AVal -> Bool
  | .float b => aF64IsNaN b
  | .strbuf _ => true
  | .f64vec xs => aF64ListHasNaN xs
  | .f32vec xs => aF32ListHasNaN xs
  | .pair a b => aHasNaN a || aHasNaN b
  | .vec xs => aHasNaNList xs
  | .rawStruct _ _ xs => aHasNaNList xs
  | .map xs => aHasNaNPairs xs
  | _ => false
@[simp] def aHasNaNList : List AVal -> Bool
  | [] => false
  | x :: xs => aHasNaN x || aHasNaNList xs
@[simp] def aHasNaNPairs : List (AVal × AVal) -> Bool
  | [] => false
  | (k, v) :: xs => aHasNaN k || aHasNaN v || aHasNaNPairs xs
end
@[simp] def aIsDataTagStr (s : String) : Bool :=
  match s.toList with
  | '_' :: '_' :: 'd' :: 'a' :: 't' :: 'a' :: '_' :: _ => true
  | _ => false
mutual
@[simp] def aHasDataTagIntCmp : AVal -> AVal -> Bool
  | .err s, .int _ => aIsDataTagStr s
  | .int _, .err s => aIsDataTagStr s
  | .pair a1 a2, .pair b1 b2 => aHasDataTagIntCmp a1 b1 || aHasDataTagIntCmp a2 b2
  | .vec xs, .vec ys => decide (xs.length = ys.length) && aHasDataTagIntCmpList xs ys
  | .rawStruct _ t xs, .vec (.sym t' :: ys) => decide (t = t' ∧ xs.length = ys.length) && aHasDataTagIntCmpList xs ys
  | .vec (.sym t' :: xs), .rawStruct _ t ys => decide (t' = t ∧ xs.length = ys.length) && aHasDataTagIntCmpList xs ys
  | .rawStruct k1 t1 xs, .rawStruct k2 t2 ys => decide (k1 = k2 ∧ t1 = t2 ∧ xs.length = ys.length) && aHasDataTagIntCmpList xs ys
  | .map xs, .map ys => aHasDataTagIntCmpMap xs ys
  | _, _ => false
@[simp] def aHasDataTagIntCmpList : List AVal -> List AVal -> Bool
  | [], [] => false
  | x :: xs, y :: ys => aHasDataTagIntCmp x y || aHasDataTagIntCmpList xs ys
  | _, _ => false
@[simp] def aHasDataTagIntCmpMap : List (AVal × AVal) -> List (AVal × AVal) -> Bool
  | [], _ => false
  | (k, v) :: rest, ys => aPairListAny (fun q => aHasDataTagIntCmp k q.1 || aHasDataTagIntCmp v q.2) ys || aHasDataTagIntCmpMap rest ys
end
@[simp] def aEqual (a b : AVal) : AVal :=
  if aHasNaN a || aHasNaN b then aUnmodelled "equal-nan" (AVal.pair a b)
  else if aHasDataTagIntCmp a b then aUnmodelled "equal-data-tag" (AVal.pair a b)
  else aBool (aValEq a b)
-- An undecidable key comparison yields a marker over the scrutinee AND every remaining key: a 1-element list
-- keeps the single-key "case-opaque" form expected by `alien-fuzz`'s `aCaseHit_int`, while multi-key lists use
-- "case-opaque-list" over the remaining vector so neither later keys nor a 1-key vector can collide.
@[simp] def aCaseHit (sc : AVal) : List AVal -> AVal
  | [] => AVal.nil
  | [k] =>
    if aHasNaN sc || aHasNaN k || aHasDataTagIntCmp sc k then aUnmodelled "case-opaque" (AVal.pair sc k)
    else if aValEq sc k then aTrue
    else AVal.nil
  | k :: k2 :: rest =>
    if aHasNaN sc || aHasNaN k || aHasDataTagIntCmp sc k then aUnmodelled "case-opaque-list" (AVal.pair sc (AVal.vec (k :: k2 :: rest)))
    else if aValEq sc k then aTrue
    else aCaseHit sc (k2 :: rest)
@[simp] def aPatEq (a b : AVal) : Option Bool :=
  if aHasNaN a || aHasNaN b || aHasDataTagIntCmp a b then none else some (aValEq a b)
@[simp] def aPatAnd : Option Bool -> Option Bool -> Option Bool
  | some false, _ => some false
  | some true, b => b
  | none, some false => some false
  | none, _ => none
@[simp] def aPatOr : Option Bool -> Option Bool -> Option Bool
  | some true, _ => some true
  | some false, b => b
  | none, _ => none
-- Selects a `match` arm from its pattern test: a decided test picks the arm or the fallthrough outright, while
-- an undecidable (none) test yields the model-dependent marker u, so BOTH the arm body and the fallthrough stay
-- live under `if aTruth ...` and neither side's free variables can be discarded by the model.
@[simp] def aPatTake : Option Bool -> AVal -> AVal
  | some true, _ => aTrue
  | some false, _ => AVal.nil
  | none, u => u

@[simp] def aCons (h t : AVal) : AVal := AVal.pair h t
@[simp] def aCar : AVal -> AVal | AVal.pair h _ => h | AVal.nil => AVal.nil | x => aUnmodelled "car-type" x
@[simp] def aListHeadOr : AVal -> AVal -> AVal | AVal.pair h _, _ => h | AVal.nil, d => d | _, _ => AVal.err "list-head-or"
@[simp] def aCdr : AVal -> AVal | AVal.pair _ t => t | AVal.nil => AVal.nil | x => aUnmodelled "cdr-type" x
@[simp] def aCadr (x : AVal) : AVal := aCar (aCdr x)
@[simp] def aCddr (x : AVal) : AVal := aCdr (aCdr x)
@[simp] def aCaar (x : AVal) : AVal := aCar (aCar x)
@[simp] def aCdar (x : AVal) : AVal := aCdr (aCar x)
@[simp] def aList : List AVal -> AVal | [] => AVal.nil | h :: t => AVal.pair h (aList t)
@[simp] def aNull : AVal -> AVal | AVal.nil => aTrue | _ => AVal.nil
@[simp] def aNot (x : AVal) : AVal := aBool (!aTruth x)
@[simp] def aPairp : AVal -> AVal | AVal.pair _ _ => aTrue | _ => AVal.nil
@[simp] def aNumP : AVal -> AVal | AVal.int _ => aTrue | _ => AVal.nil
@[simp] def aIsFix61 : AVal -> AVal
  | AVal.int n => if decide (-1152921504606846976 ≤ n ∧ n ≤ 1152921504606846975) then aTrue else AVal.nil
  | _ => AVal.nil
@[simp] def aSymP : AVal -> AVal | AVal.sym _ => aTrue | _ => AVal.nil
@[simp] def aStrP : AVal -> AVal | AVal.str _ => aTrue | _ => AVal.nil
@[simp] def aVecP : AVal -> AVal | AVal.vec _ => aTrue | AVal.rawStruct _ _ _ => aTrue | _ => AVal.nil
@[simp] def aI64VecP : AVal -> AVal | AVal.i64vec _ => aTrue | _ => AVal.nil
@[simp] def aF64VecP : AVal -> AVal | AVal.f64vec _ => aTrue | _ => AVal.nil
@[simp] def aF32VecP : AVal -> AVal | AVal.f32vec _ => aTrue | _ => AVal.nil
@[simp] def aI32VecP : AVal -> AVal | AVal.i32vec _ => aTrue | _ => AVal.nil
@[simp] def aU8VecP : AVal -> AVal | AVal.u8vec _ => aTrue | _ => AVal.nil
@[simp] def aMapP : AVal -> AVal | AVal.map _ => aTrue | _ => AVal.nil

-- Keep common scalar keys reducible in kernel computations. Compound keys use native structural equality.
@[simp] def aKeyEq : AVal -> AVal -> Bool
  | .sym x, .sym y => decide (x = y)
  | .str x, .str y => decide (x = y)
  | .int x, .int y => decide (x = y)
  | .nil, .nil => true
  | x, y => aValEq x y
@[simp] def aMapEmpty : AVal := AVal.map []
@[simp] def aMapAnyDataTagCmp (k : AVal) : List (AVal × AVal) -> Bool
  | [] => false
  | (k', _) :: rest => aHasDataTagIntCmp k k' || aMapAnyDataTagCmp k rest
@[simp] theorem aMapAnyDataTagCmp_sym (s : String) (kvs : List (AVal × AVal)) :
    aMapAnyDataTagCmp (AVal.sym s) kvs = false := by
  induction kvs with | nil => rfl | cons hd tl ih => simp [aMapAnyDataTagCmp, aHasDataTagIntCmp, ih]
@[simp] theorem aMapAnyDataTagCmp_str (s : List UInt8) (kvs : List (AVal × AVal)) :
    aMapAnyDataTagCmp (AVal.str s) kvs = false := by
  induction kvs with | nil => rfl | cons hd tl ih => simp [aMapAnyDataTagCmp, aHasDataTagIntCmp, ih]
@[simp] theorem aMapAnyDataTagCmp_nil (kvs : List (AVal × AVal)) :
    aMapAnyDataTagCmp AVal.nil kvs = false := by
  induction kvs with | nil => rfl | cons hd tl ih => simp [aMapAnyDataTagCmp, aHasDataTagIntCmp, ih]
@[simp] def aMapGetList (k : AVal) : List (AVal × AVal) -> AVal
  | [] => AVal.nil
  | (k', v') :: rest => if aKeyEq k k' then v' else aMapGetList k rest
@[simp] def aMapGet : AVal -> AVal -> AVal
  | AVal.map kvs, k => if aHasNaN k then aUnmodelled "map-get-nan" (AVal.pair (AVal.map kvs) k) else if aMapAnyDataTagCmp k kvs then aUnmodelled "map-get-data-tag" (AVal.pair (AVal.map kvs) k) else aMapGetList k kvs
  | _, _ => AVal.nil
@[simp] def aMapGetOrList (k d : AVal) : List (AVal × AVal) -> AVal
  | [] => d
  | (k', v') :: rest => if aKeyEq k k' then v' else aMapGetOrList k d rest
-- Wave-T15: call-by-value `map-get-or` evaluates all three arguments, so an error in any of them propagates
-- even when the key is present (a trapping default is never discarded).
@[simp] def aMapGetOr : AVal -> AVal -> AVal -> AVal
  | AVal.err e, _, _ => AVal.err e
  | _, AVal.err e, _ => AVal.err e
  | _, _, AVal.err e => AVal.err e
  | AVal.map kvs, k, d => if aHasNaN k then aUnmodelled "map-get-or-nan" (AVal.pair (AVal.map kvs) k) else if aMapAnyDataTagCmp k kvs then aUnmodelled "map-get-or-data-tag" (AVal.pair (AVal.map kvs) k) else aMapGetOrList k d kvs
  | _, _, _ => AVal.err "map-get-or"
@[simp] def aMapRemoveList (k : AVal) : List (AVal × AVal) -> List (AVal × AVal)
  | [] => []
  | (k', v') :: rest => if aKeyEq k k' then aMapRemoveList k rest else (k', v') :: aMapRemoveList k rest
@[simp] def aMapPut : AVal -> AVal -> AVal -> AVal
  | AVal.map kvs, k, v => if aHasNaN k then aUnmodelled "map-put-nan" (AVal.pair (AVal.map kvs) (AVal.pair k v)) else if aMapAnyDataTagCmp k kvs then aUnmodelled "map-put-data-tag" (AVal.pair (AVal.map kvs) (AVal.pair k v)) else AVal.map ((k, v) :: aMapRemoveList k kvs)
  | m, k, v => if aHasNaN k then aUnmodelled "map-put-nan" (AVal.pair m (AVal.pair k v)) else AVal.map [(k, v)]
@[simp] def aMapHasList (k : AVal) : List (AVal × AVal) -> Bool
  | [] => false
  | (k', _) :: rest => if aKeyEq k k' then true else aMapHasList k rest
@[simp] def aMapHas : AVal -> AVal -> AVal
  | AVal.map kvs, k => if aHasNaN k then aUnmodelled "map-has-nan" (AVal.pair (AVal.map kvs) k) else if aMapAnyDataTagCmp k kvs then aUnmodelled "map-has-data-tag" (AVal.pair (AVal.map kvs) k) else aBool (aMapHasList k kvs)
  | _, _ => AVal.nil
@[simp] def aMapDel : AVal -> AVal -> AVal
  | AVal.map kvs, k => if aHasNaN k then aUnmodelled "map-del-nan" (AVal.pair (AVal.map kvs) k) else if aMapAnyDataTagCmp k kvs then aUnmodelled "map-del-data-tag" (AVal.pair (AVal.map kvs) k) else AVal.map (aMapRemoveList k kvs)
  | _, _ => AVal.map []
@[simp] def aMapLen : AVal -> AVal | AVal.map kvs => AVal.int kvs.length | _ => AVal.nil
-- Wave-T15 record predicates: boolean presence, no duplicate keys, and the entry count as a Nat.
@[simp] def aMapHasB : AVal -> AVal -> Bool | AVal.map kvs, k => aMapHasList k kvs | _, _ => false
@[simp] def aMapNoDupList : List (AVal × AVal) -> Bool
  | [] => true
  | (k, _) :: rest => !(aMapHasList k rest) && aMapNoDupList rest
@[simp] def aMapNoDup : AVal -> Bool | AVal.map kvs => aMapNoDupList kvs | _ => false
@[simp] def aMapLenN : AVal -> Nat | AVal.map kvs => kvs.length | _ => 0
-- Distinct key classes share no matching stored key.
def aKeysDisjoint (k1 k2 : AVal) : Prop :=
  aKeyEq k2 k1 = false ∧ ∀ key, aKeyEq k1 key = true → aKeyEq k2 key = false
@[simp] theorem aMapGetList_remove_ne (k1 k2 : AVal) (kvs : List (AVal × AVal)) (h : aKeysDisjoint k1 k2) :
    aMapGetList k2 (aMapRemoveList k1 kvs) = aMapGetList k2 kvs := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    cases hk : aKeyEq k1 k with
    | false => simp [-aKeyEq, aMapGetList, aMapRemoveList, hk, ih]
    | true => simp [-aKeyEq, aMapGetList, aMapRemoveList, hk, h.2 k hk, ih]
@[simp] theorem aMapGetOrList_remove_ne (k1 k2 d : AVal) (kvs : List (AVal × AVal)) (h : aKeysDisjoint k1 k2) :
    aMapGetOrList k2 d (aMapRemoveList k1 kvs) = aMapGetOrList k2 d kvs := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    cases hk : aKeyEq k1 k with
    | false => simp [-aKeyEq, aMapGetOrList, aMapRemoveList, hk, ih]
    | true => simp [-aKeyEq, aMapGetOrList, aMapRemoveList, hk, h.2 k hk, ih]
@[simp] theorem aMapHasList_remove_ne (k1 k2 : AVal) (kvs : List (AVal × AVal)) (h : aKeysDisjoint k1 k2) :
    aMapHasList k2 (aMapRemoveList k1 kvs) = aMapHasList k2 kvs := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    cases hk : aKeyEq k1 k with
    | false => simp [-aKeyEq, aMapHasList, aMapRemoveList, hk, ih]
    | true => simp [-aKeyEq, aMapHasList, aMapRemoveList, hk, h.2 k hk, ih]
-- aVecRaw: raw element read (used only by data-constructor tag tests). A data-constructor tag is a runtime-assigned
-- numeric id (compilation dependent, printed as a number), modelled by the err marker `AVal.err tag`; aVecRef therefore
-- returns the model-dependent aUnmodelled for any err element (a data tag, or the product of a trap).
@[simp] def aVecRaw : AVal -> AVal -> AVal
  | AVal.err e, _ => AVal.err e
  | AVal.vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "vec-ref-oob" (AVal.pair (AVal.vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some x => x
      | none => aUnmodelled "vec-ref-oob" (AVal.pair (AVal.vec xs) (AVal.int i))
  | AVal.rawStruct k tag fs, AVal.int i =>
    let xs := AVal.sym tag :: fs
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "vec-ref-oob" (AVal.pair (AVal.rawStruct k tag fs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some x => x
      | none => aUnmodelled "vec-ref-oob" (AVal.pair (AVal.rawStruct k tag fs) (AVal.int i))
  | v, i => aUnmodelled "vec-ref-type" (AVal.pair v i)
@[simp] def aVecRef : AVal -> AVal -> AVal
  | AVal.err e, i => aUnmodelled "vec-ref-err" (AVal.pair (AVal.err e) i)
  | AVal.vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "vec-ref-oob" (AVal.pair (AVal.vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some (AVal.err _) => aUnmodelled "vec-ref-err" (AVal.pair (AVal.vec xs) (AVal.int i))
      | some x => x
      | none => aUnmodelled "vec-ref-oob" (AVal.pair (AVal.vec xs) (AVal.int i))
  | AVal.rawStruct k tag fs, AVal.int i =>
    let xs := AVal.sym tag :: fs
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "vec-ref-oob" (AVal.pair (AVal.rawStruct k tag fs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some (AVal.err _) => aUnmodelled "vec-ref-err" (AVal.pair (AVal.rawStruct k tag fs) (AVal.int i))
      | some x => x
      | none => aUnmodelled "vec-ref-oob" (AVal.pair (AVal.rawStruct k tag fs) (AVal.int i))
  | v, i => aUnmodelled "vec-ref-type" (AVal.pair v i)
@[simp] def aPatDataTag (sv : AVal) (tag : String) : Option Bool :=
  match sv with
  | AVal.vec (AVal.err t :: _) => if aIsDataTagStr t then some (decide (t = tag)) else some false
  | AVal.vec (AVal.int _ :: _) => none
  | AVal.err t => if aIsDataTagStr t then some (decide (t = tag)) else some false
  | _ => some false
@[simp] def aVecGetOr (v i d : AVal) : AVal :=
  match v, i with
  | AVal.err _, _ => aUnmodelled "vec-get-or-err" (AVal.pair v i)
  | AVal.vec xs, AVal.int idx =>
    let ridx := if idx < 0 then idx + Int.ofNat xs.length else idx
    if ridx < 0 then d
    else match xs[ridx.toNat]? with
      | none => d
      | some (AVal.err _) => aUnmodelled "vec-get-or-err" (AVal.pair v i)
      | some x => x
  | AVal.vec _, _ => AVal.err "vec-get-or-index"
  | AVal.rawStruct _ tag fs, AVal.int idx =>
    let xs := AVal.sym tag :: fs
    let ridx := if idx < 0 then idx + Int.ofNat xs.length else idx
    if ridx < 0 then d
    else match xs[ridx.toNat]? with
      | none => d
      | some (AVal.err _) => aUnmodelled "vec-get-or-err" (AVal.pair v i)
      | some x => x
  | AVal.rawStruct _ _ _, _ => AVal.err "vec-get-or-index"
  | _, _ => AVal.err "vec-get-or-vec"
@[simp] def aVecLen : AVal -> AVal
  | AVal.vec xs => AVal.int xs.length
  | AVal.rawStruct _ _ fs => AVal.int (fs.length + 1)
  | _ => AVal.nil
-- Typed i64 range guards (runtime: a typed i64 parameter / return / struct or data field outside the 61-bit fixnum range
-- raises "i64 overflow"; all-i64 (raw) struct fields accept the full signed 64-bit range; a non-integer raises a type
-- error).  A violated guard yields the unspecified-behaviour marker AVal.err or model-dependent aUnmodelled.
@[simp] def aIn61 : AVal -> Bool
  | AVal.int n => decide (-1152921504606846976 <= n ∧ n <= 1152921504606846975)
  | _ => false
@[simp] def aIn64 : AVal -> Bool
  | AVal.int n => decide (-9223372036854775808 <= n ∧ n <= 9223372036854775807)
  | _ => false
-- Wave-T11 exact `int` and numeric `num`: an `int` is an arbitrary-precision mathematical integer with NO
-- fix61 range (a typed `int` parameter / return / field only has to BE an integer at runtime), and a `num`
-- is the numeric union i64 | int | f64.  Neither carries a 61-bit assumption, so no fx wrap/trap fact is
-- ever available from them; the extractor fails closed on every fx op over `int` and on all arithmetic
-- over `num` instead of modelling it.
@[simp] def aIsInt : AVal -> Bool | AVal.int _ => true | _ => false
@[simp] def aIsNum : AVal -> Bool | AVal.int _ => true | AVal.float _ => true | _ => false
@[simp] def aGuard (ok : Bool) (v : AVal) : AVal := if ok then v else AVal.err "i64-range"
@[simp] def aRet61 (v : AVal) : AVal := if aIn61 v then v else AVal.err "i64-range"
@[simp] def aGuardTy (ok : Bool) (x v : AVal) : AVal := if ok then v else aUnmodelled "type" (AVal.pair x v)
@[simp] def aGuardUnion (ok : Bool) (x v : AVal) : AVal := if ok then v else aUnmodelled "union" (AVal.pair x v)
@[simp] def aGuardUnmodelled (tag : String) (x v : AVal) : AVal := aUnmodelled tag (AVal.pair x v)
@[simp] def aGuardOptUnmodelled (tag : String) (x v : AVal) : AVal :=
  match x with
  | AVal.nil => v
  | _ => aUnmodelled tag (AVal.pair x v)
def aIsPid (v : AVal) : Bool := AValModel.isPid v
@[simp] theorem aTruth_if_true_nil (b : Bool) : (match (if b = true then aTrue else AVal.nil) with | AVal.nil => false | _ => true) = b := by cases b <;> rfl
def aIsUnmodelledTag (tag : String) (v : AVal) : Bool := AValModel.isUnmodelledTag tag v
@[simp] def aIsBoolMember : AVal -> Bool
  | AVal.nil => true
  | AVal.sym "t" => true
  | v => aIsUnmodelledTag "bool" v
@[simp] def aIsUnion : List (AVal -> Bool) -> AVal -> Bool
  | [], _ => false
  | p :: ps, v => p v || aIsUnion ps v
@[simp] def aIsFloat : AVal -> Bool | AVal.float _ => true | _ => false
@[simp] def aVecSet : AVal -> AVal -> AVal -> AVal
  | AVal.vec xs, AVal.int i, v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "vec-set-oob" (AVal.pair (AVal.vec xs) (AVal.pair (AVal.int i) v))
    else AVal.vec (xs.set ridx.toNat v)
  | AVal.rawStruct k tag fs, AVal.int i, v =>
    let n := fs.length + 1
    let ridx := if i < 0 then i + Int.ofNat n else i
    if ridx < 0 || ridx >= Int.ofNat n then aUnmodelled "vec-set-oob" (AVal.pair (AVal.rawStruct k tag fs) (AVal.pair (AVal.int i) v))
    else if ridx == 0 then AVal.vec (v :: fs)
    else
      let fs' := fs.set (ridx - 1).toNat v
      if k == 0 && aIn64 v then AVal.rawStruct 0 tag fs'
      else if k == 1 && aIsFloat v then AVal.rawStruct 1 tag fs'
      else AVal.vec (AVal.sym tag :: fs')
  | x, i, v => aUnmodelled "vec-set-type" (AVal.pair x (AVal.pair i v))
@[simp] def aIsStr : AVal -> Bool | AVal.str _ => true | _ => false
@[simp] def aIsSym : AVal -> Bool | AVal.sym _ => true | _ => false
@[simp] def aIsPair : AVal -> Bool | AVal.pair _ _ => true | _ => false
@[simp] def aIsList : AVal -> Bool | AVal.nil => true | AVal.pair _ _ => true | _ => false
@[simp] def aIsVec : AVal -> Bool | AVal.vec _ => true | AVal.rawStruct _ _ _ => true | _ => false
@[simp] def aIsPvec : AVal -> Bool
  | AVal.vec [AVal.sym "__pvec", AVal.int cnt, AVal.int sh, root, AVal.vec tail] =>
    decide (0 <= cnt ∧ cnt <= 1152921504606846975 ∧ 5 <= sh ∧ sh <= 60 ∧ sh % 5 = 0 ∧ tail.length = 32) &&
    (match root with | AVal.nil => true | AVal.vec r => decide (r.length = 32) | _ => false)
  | _ => false
@[simp] def aIsMap : AVal -> Bool | AVal.map _ => true | _ => false
@[simp] def aIsI64Vec : AVal -> Bool | AVal.i64vec _ => true | _ => false
@[simp] def aIsF64Vec : AVal -> Bool | AVal.f64vec _ => true | _ => false
@[simp] def aIsF32Vec : AVal -> Bool | AVal.f32vec _ => true | _ => false
@[simp] def aIsI32Vec : AVal -> Bool | AVal.i32vec _ => true | _ => false
@[simp] def aIsU8Vec : AVal -> Bool | AVal.u8vec _ => true | _ => false
@[simp] def aIsOpt (p : AVal -> Bool) : AVal -> Bool
  | AVal.nil => true
  | v => p v
@[simp] def aIsTuple (n : Nat) : AVal -> Bool
  | AVal.vec xs => decide (xs.length = n)
  | _ => false
-- Plain-vec length guard matching AOT's subtag-104 check (rejects rawStruct subtags 120/152;
-- boxed structs are subtag-104 vectors of nf + 1 elements incl. their slot-0 tag, matching aIsTuple and vec-len).
@[simp] def aIsVecLen (n : Nat) : AVal -> Bool
  | AVal.vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsI64VecLen (n : Nat) : AVal -> Bool
  | AVal.i64vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsI32VecLen (n : Nat) : AVal -> Bool
  | AVal.i32vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsU8VecLen (n : Nat) : AVal -> Bool
  | AVal.u8vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsF64VecLen (n : Nat) : AVal -> Bool
  | AVal.f64vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsF32VecLen (n : Nat) : AVal -> Bool
  | AVal.f32vec xs => decide (xs.length = n)
  | _ => false
@[simp] def aIsRawStruct (kind : Nat) (tag : String) (nf : Nat) : AVal -> Bool
  | AVal.rawStruct k t fs => decide (k = kind ∧ t = tag ∧ fs.length = nf)
  | _ => false
@[simp] def aIsBoxedStruct (tag : String) (nf : Nat) : AVal -> Bool
  | AVal.vec (AVal.sym t :: fs) => decide (t = tag ∧ fs.length = nf)
  | _ => false
@[simp] def aIsDataTag (tag : String) : AVal -> Bool
  | AVal.vec (AVal.err t :: _) => if aIsDataTagStr t then decide (t = tag) else false
  | AVal.vec (AVal.int k :: rest) => aIsUnmodelledTag ("data:" ++ tag) (AVal.vec (AVal.int k :: rest))
  | _ => false
@[simp] def aI64VecMake : AVal -> AVal -> AVal
  | AVal.int n, AVal.int v => if n < 0 then AVal.nil else AVal.i64vec (List.replicate n.toNat v)
  | _, _ => AVal.err "type"
@[simp] def aPairListToInts : AVal -> List Int
  | AVal.pair (AVal.int h) t => h :: aPairListToInts t
  | AVal.pair _ t => 0 :: aPairListToInts t
  | _ => []
@[simp] def aI64VecFromList (xs : AVal) : AVal := AVal.i64vec (aPairListToInts xs)
@[simp] def aI64VecLen : AVal -> AVal | AVal.i64vec xs => AVal.int xs.length | _ => AVal.err "type"
@[simp] def aI64VecRef : AVal -> AVal -> AVal
  | AVal.i64vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "i64-vec-ref-oob" (AVal.pair (AVal.i64vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some v => AVal.int v
      | none => aUnmodelled "i64-vec-ref-oob" (AVal.pair (AVal.i64vec xs) (AVal.int i))
  | v, i => aUnmodelled "i64-vec-ref-type" (AVal.pair v i)
@[simp] def aI64VecSet : AVal -> AVal -> AVal -> AVal
  | AVal.i64vec xs, AVal.int i, AVal.int v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "i64-vec-set-oob" (AVal.pair (AVal.i64vec xs) (AVal.pair (AVal.int i) (AVal.int v))) else AVal.i64vec (xs.set ridx.toNat v)
  | x, i, v => aUnmodelled "i64-vec-set-type" (AVal.pair x (AVal.pair i v))
@[simp] def aSumInts : List Int -> Int
  | [] => 0
  | n :: rest => n + aSumInts rest
@[simp] def aI64VecSum : AVal -> AVal | AVal.i64vec xs => AVal.int (aSumInts xs) | _ => AVal.err "type"
@[simp] def aI64VecLenTyped (xs : List Int) : Int := Int.ofNat xs.length
@[simp] def aI64VecMakeTyped (n v : Int) : List Int := if n < 0 then [] else List.replicate n.toNat v
@[simp] def aI64VecRefTyped (xs : List Int) (i : Int) : Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then 0 else (xs[ridx.toNat]?.getD 0)
@[simp] def aI64VecSetTyped (xs : List Int) (i v : Int) : List Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then xs else xs.set ridx.toNat v
@[simp] theorem aI64VecLenTyped_set (xs : List Int) (i v : Int) :
    aI64VecLenTyped (aI64VecSetTyped xs i v) = aI64VecLenTyped xs := by
  unfold aI64VecLenTyped aI64VecSetTyped; dsimp only; repeat (first | rfl | split | simp)
@[simp] def aValToFloat : AVal -> Float
  | AVal.float bits => Float.ofBits bits
  | AVal.int n => Int.toFloat n
  | _ => 0.0
@[simp] def aValToF64Bits (v : AVal) : UInt64 := (aValToFloat v).toBits
@[simp] def aF64VecRef : AVal -> AVal -> AVal
  | AVal.f64vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "f64-vec-ref-oob" (AVal.pair (AVal.f64vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some b => AVal.float b
      | none => aUnmodelled "f64-vec-ref-oob" (AVal.pair (AVal.f64vec xs) (AVal.int i))
  | v, i => aUnmodelled "f64-vec-ref-type" (AVal.pair v i)
@[simp] def aF64VecSet : AVal -> AVal -> AVal -> AVal
  | AVal.f64vec xs, AVal.int i, v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "f64-vec-set-oob" (AVal.pair (AVal.f64vec xs) (AVal.pair (AVal.int i) v)) else AVal.f64vec (xs.set ridx.toNat (aValToF64Bits v))
  | x, i, v => aUnmodelled "f64-vec-set-type" (AVal.pair x (AVal.pair i v))
-- Round an integer's magnitude directly to f32, using the significand's low bit for ties.
@[simp] def aIntToF32Bits (n : Int) : UInt32 :=
  let mag := n.natAbs
  let e := mag.log2
  let sign : Nat := if n < 0 then 2147483648 else 0
  if mag = 0 then 0
  else if e > 127 then UInt32.ofNat (sign + 2139095040)
  else
    let step := 2 ^ (e - 23)
    let q := mag / step
    let r := mag % step
    let mant := if e < 23 then q * 2 ^ (23 - e)
                else if 2 * r > step ∨ (2 * r = step ∧ q % 2 = 1) then q + 1 else q
    UInt32.ofNat (sign + (e + 126) * 8388608 + mant)
@[simp] def aIntToF32Float (n : Int) : Float := (Float32.ofBits (aIntToF32Bits n)).toFloat
@[simp] def aValToF32Bits : AVal -> UInt32
  | AVal.int n => aIntToF32Bits n
  | v => (aValToFloat v).toFloat32.toBits
@[simp] def aI32Wrap (n : Int) : Int :=
  let m := n % 4294967296
  if m >= 2147483648 then m - 4294967296 else m
@[simp] def aU8Wrap (n : Int) : Int := n % 256
@[simp] def aF32VecMake : AVal -> AVal -> AVal
  | AVal.int n, v => if n < 0 then AVal.nil else AVal.f32vec (List.replicate n.toNat (aValToF32Bits v))
  | _, _ => AVal.err "type"
@[simp] def aPairListToF32Bits : AVal -> List UInt32
  | AVal.pair h t => aValToF32Bits h :: aPairListToF32Bits t
  | _ => []
@[simp] def aF32VecFromList (xs : AVal) : AVal := AVal.f32vec (aPairListToF32Bits xs)
@[simp] def aF32VecLen : AVal -> AVal | AVal.f32vec xs => AVal.int xs.length | _ => AVal.err "type"
@[simp] def aF32VecRef : AVal -> AVal -> AVal
  | AVal.f32vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "f32-vec-ref-oob" (AVal.pair (AVal.f32vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some b => AVal.float (Float32.ofBits b).toFloat.toBits
      | none => aUnmodelled "f32-vec-ref-oob" (AVal.pair (AVal.f32vec xs) (AVal.int i))
  | v, i => aUnmodelled "f32-vec-ref-type" (AVal.pair v i)
@[simp] def aF32VecSet : AVal -> AVal -> AVal -> AVal
  | AVal.f32vec xs, AVal.int i, v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "f32-vec-set-oob" (AVal.pair (AVal.f32vec xs) (AVal.pair (AVal.int i) v)) else AVal.f32vec (xs.set ridx.toNat (aValToF32Bits v))
  | x, i, v => aUnmodelled "f32-vec-set-type" (AVal.pair x (AVal.pair i v))
@[simp] def aF32VecAdd : AVal -> AVal -> AVal
  | AVal.f32vec xs, AVal.f32vec ys =>
    if xs.length != ys.length then AVal.err "pvec-len"
    else AVal.f32vec (List.zipWith (fun a b => (Float32.ofBits a + Float32.ofBits b).toBits) xs ys)
  | _, _ => AVal.err "type"
@[simp] def aF32VecScale : AVal -> AVal -> AVal
  | AVal.f32vec xs, s =>
    let sb := aValToF32Bits s
    AVal.f32vec (xs.map (fun a => (Float32.ofBits a * Float32.ofBits sb).toBits))
  | _, _ => AVal.err "type"
@[simp] def aF32VecDot : AVal -> AVal -> AVal
  | AVal.f32vec xs, AVal.f32vec ys =>
    if xs.length != ys.length then AVal.err "pvec-len"
    else AVal.float (List.foldl (fun acc p => acc + (Float32.ofBits p.1).toFloat * (Float32.ofBits p.2).toFloat) 0.0 (xs.zip ys)).toBits
  | _, _ => AVal.err "type"
@[simp] def aF32VecSum : AVal -> AVal
  | AVal.f32vec xs => AVal.float (xs.foldl (fun acc b => acc + (Float32.ofBits b).toFloat) 0.0).toBits
  | _ => AVal.err "type"
@[simp] def aI32VecMake : AVal -> AVal -> AVal
  | AVal.int n, AVal.int v => if n < 0 then AVal.nil else AVal.i32vec (List.replicate n.toNat (aI32Wrap v))
  | _, _ => AVal.err "type"
@[simp] def aPairListToI32s : AVal -> List Int
  | AVal.pair (AVal.int h) t => aI32Wrap h :: aPairListToI32s t
  | AVal.pair _ t => 0 :: aPairListToI32s t
  | _ => []
@[simp] def aI32VecFromList (xs : AVal) : AVal := AVal.i32vec (aPairListToI32s xs)
@[simp] def aI32VecLen : AVal -> AVal | AVal.i32vec xs => AVal.int xs.length | _ => AVal.err "type"
@[simp] def aI32VecRef : AVal -> AVal -> AVal
  | AVal.i32vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "i32-vec-ref-oob" (AVal.pair (AVal.i32vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some v => AVal.int (aI32Wrap v)
      | none => aUnmodelled "i32-vec-ref-oob" (AVal.pair (AVal.i32vec xs) (AVal.int i))
  | v, i => aUnmodelled "i32-vec-ref-type" (AVal.pair v i)
@[simp] def aI32VecSet : AVal -> AVal -> AVal -> AVal
  | AVal.i32vec xs, AVal.int i, AVal.int v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "i32-vec-set-oob" (AVal.pair (AVal.i32vec xs) (AVal.pair (AVal.int i) (AVal.int v))) else if v < -2147483648 || v > 2147483647 then aUnmodelled "i32-vec-set-range" (AVal.pair (AVal.i32vec xs) (AVal.pair (AVal.int i) (AVal.int v))) else AVal.i32vec (xs.set ridx.toNat (aI32Wrap v))
  | x, i, v => aUnmodelled "i32-vec-set-type" (AVal.pair x (AVal.pair i v))
@[simp] def aI32VecAdd : AVal -> AVal -> AVal
  | AVal.i32vec xs, AVal.i32vec ys =>
    if xs.length != ys.length then AVal.err "pvec-len"
    else AVal.i32vec (List.zipWith (fun a b => aI32Wrap (a + b)) xs ys)
  | _, _ => AVal.err "type"
@[simp] def aI32VecDot : AVal -> AVal -> AVal
  | AVal.i32vec xs, AVal.i32vec ys =>
    if xs.length != ys.length then AVal.err "pvec-len"
    else AVal.int (List.foldl (fun acc p => acc + aI32Wrap p.1 * aI32Wrap p.2) 0 (xs.zip ys))
  | _, _ => AVal.err "type"
@[simp] def aI32VecSum : AVal -> AVal | AVal.i32vec xs => AVal.int (aSumInts (xs.map aI32Wrap)) | _ => AVal.err "type"
@[simp] def aU8VecMake : AVal -> AVal -> AVal
  | AVal.int n, AVal.int v => if n < 0 then AVal.nil else AVal.u8vec (List.replicate n.toNat (aU8Wrap v))
  | _, _ => AVal.err "type"
@[simp] def aPairListToU8s : AVal -> List Int
  | AVal.pair (AVal.int h) t => aU8Wrap h :: aPairListToU8s t
  | AVal.pair _ t => 0 :: aPairListToU8s t
  | _ => []
@[simp] def aU8VecFromList (xs : AVal) : AVal := AVal.u8vec (aPairListToU8s xs)
@[simp] def aU8VecLen : AVal -> AVal | AVal.u8vec xs => AVal.int xs.length | _ => AVal.err "type"
@[simp] def aU8VecRef : AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int i =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 then aUnmodelled "u8-vec-ref-oob" (AVal.pair (AVal.u8vec xs) (AVal.int i))
    else match xs[ridx.toNat]? with
      | some v => AVal.int (aU8Wrap v)
      | none => aUnmodelled "u8-vec-ref-oob" (AVal.pair (AVal.u8vec xs) (AVal.int i))
  | v, i => aUnmodelled "u8-vec-ref-type" (AVal.pair v i)
@[simp] def aU8VecSet : AVal -> AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int i, AVal.int v =>
    let ridx := if i < 0 then i + Int.ofNat xs.length else i
    if ridx < 0 || ridx >= Int.ofNat xs.length then aUnmodelled "u8-vec-set-oob" (AVal.pair (AVal.u8vec xs) (AVal.pair (AVal.int i) (AVal.int v))) else if v < 0 || v > 255 then aUnmodelled "u8-vec-set-range" (AVal.pair (AVal.u8vec xs) (AVal.pair (AVal.int i) (AVal.int v))) else AVal.u8vec (xs.set ridx.toNat (aU8Wrap v))
  | x, i, v => aUnmodelled "u8-vec-set-type" (AVal.pair x (AVal.pair i v))
@[simp] def aU8FindList (target : Int) (idx : Int) : List Int -> Int
  | [] => -1
  | x :: xs => if x == target then idx else aU8FindList target (idx + 1) xs
@[simp] def aU8VecFind : AVal -> AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int ch, AVal.int start =>
    if start < 0 || start > Int.ofNat xs.length then AVal.err "oob"
    else AVal.int (aU8FindList (aU8Wrap ch) start (xs.drop start.toNat))
  | _, _, _ => AVal.err "type"
@[simp] def aU8VecSum : AVal -> AVal | AVal.u8vec xs => AVal.int (aSumInts (xs.map aU8Wrap)) | _ => AVal.err "type"
@[simp] def aI32VecLenTyped (xs : List Int) : Int := Int.ofNat xs.length
@[simp] def aI32VecMakeTyped (n v : Int) : List Int := if n < 0 then [] else List.replicate n.toNat (aI32Wrap v)
@[simp] def aI32VecRefTyped (xs : List Int) (i : Int) : Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then 0 else aI32Wrap (xs[ridx.toNat]?.getD 0)
@[simp] def aI32VecSetTyped (xs : List Int) (i v : Int) : List Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then xs else xs.set ridx.toNat (aI32Wrap v)
@[simp] def aI32VecAddTyped (xs ys : List Int) : List Int := List.zipWith (fun a b => aI32Wrap (a + b)) xs ys
@[simp] def aI32VecDotTyped (xs ys : List Int) : Int :=
  List.foldl (fun acc p => acc + aI32Wrap p.1 * aI32Wrap p.2) 0 (xs.zip ys)
@[simp] def aI32VecSumTyped (xs : List Int) : Int := aSumInts (xs.map aI32Wrap)
@[simp] theorem aI32VecLenTyped_set (xs : List Int) (i v : Int) :
    aI32VecLenTyped (aI32VecSetTyped xs i v) = aI32VecLenTyped xs := by
  unfold aI32VecLenTyped aI32VecSetTyped; dsimp only; repeat (first | rfl | split | simp)
@[simp] def aU8VecLenTyped (xs : List Int) : Int := Int.ofNat xs.length
@[simp] def aU8VecMakeTyped (n v : Int) : List Int := if n < 0 then [] else List.replicate n.toNat (aU8Wrap v)
@[simp] def aU8VecRefTyped (xs : List Int) (i : Int) : Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then 0 else aU8Wrap (xs[ridx.toNat]?.getD 0)
@[simp] def aU8VecSetTyped (xs : List Int) (i v : Int) : List Int :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then xs else xs.set ridx.toNat (aU8Wrap v)
@[simp] theorem aU8VecLenTyped_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)
@[simp] def aU8VecFindTyped (xs : List Int) (ch start : Int) : Int :=
  if start < 0 || start >= Int.ofNat xs.length then -1
  else aU8FindList (aU8Wrap ch) start (xs.drop start.toNat)
@[simp] def aF32Cast (x : Float) : Float := x.toFloat32.toFloat
@[simp] def aF32VecLenTyped (xs : List Float) : Int := Int.ofNat xs.length
@[simp] def aF32VecMakeTyped (n : Int) (v : Float) : List Float := if n < 0 then [] else List.replicate n.toNat (aF32Cast v)
@[simp] def aF32VecRefTyped (xs : List Float) (i : Int) : Float :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then 0.0 else aF32Cast (xs[ridx.toNat]?.getD 0.0)
@[simp] def aF32VecSetTyped (xs : List Float) (i : Int) (v : Float) : List Float :=
  let ridx := if i < 0 then i + Int.ofNat xs.length else i
  if ridx < 0 then xs else xs.set ridx.toNat (aF32Cast v)
@[simp] theorem aF32VecLenTyped_set (xs : List Float) (i : Int) (v : Float) :
    aF32VecLenTyped (aF32VecSetTyped xs i v) = aF32VecLenTyped xs := by
  unfold aF32VecLenTyped aF32VecSetTyped; dsimp only; repeat (first | rfl | split | simp)
@[simp] def aF32VecAddTyped (xs ys : List Float) : List Float :=
  List.zipWith (fun a b => (a.toFloat32 + b.toFloat32).toFloat) xs ys
@[simp] def aF32VecScaleTyped (xs : List Float) (s : Float) : List Float :=
  let s32 := s.toFloat32
  xs.map (fun a => (a.toFloat32 * s32).toFloat)
@[simp] theorem aF32VecLenTyped_scale (xs : List Float) (s : Float) :
    aF32VecLenTyped (aF32VecScaleTyped xs s) = aF32VecLenTyped xs := by
  simp [aF32VecLenTyped, aF32VecScaleTyped]
@[simp] def aF32VecDotTyped (xs ys : List Float) : Float :=
  List.foldl (fun acc p => acc + (p.1.toFloat32.toFloat * p.2.toFloat32.toFloat)) 0.0 (xs.zip ys)
@[simp] def aF32VecSumTyped (xs : List Float) : Float :=
  xs.foldl (fun acc x => acc + x.toFloat32.toFloat) 0.0
@[simp] def aAppend : AVal -> AVal -> AVal | AVal.pair h t, b => AVal.pair h (aAppend t b) | _, b => b
@[simp] def aRevAcc : AVal -> AVal -> AVal | AVal.pair h t, acc => aRevAcc t (AVal.pair h acc) | _, acc => acc
@[simp] def aReverse (xs : AVal) : AVal := aRevAcc xs AVal.nil
@[simp] def aLenAcc : AVal -> Int -> Int | AVal.pair _ t, n => aLenAcc t (n + 1) | _, n => n
-- runtime `length`: pair chain length; vector element count; string byte count; 0 for every other value (incl. typed vectors, maps, atoms)
@[simp] def aLength : AVal -> AVal | AVal.vec xs => AVal.int xs.length | AVal.rawStruct _ _ fs => AVal.int (fs.length + 1) | AVal.str s => AVal.int (Int.ofNat s.length) | xs => AVal.int (aLenAcc xs 0)
@[simp] def aNthNat : Nat -> AVal -> AVal
  | 0, AVal.pair h _ => h
  | n + 1, AVal.pair _ t => aNthNat n t
  | _, _ => AVal.nil
@[simp] def aNth : AVal -> AVal -> AVal
  | AVal.int i, xs => if i < 0 then AVal.nil else aNthNat i.toNat xs
  | _, _ => AVal.nil
-- A key whose comparison with an element pairs a data-constructor tag with an integer (equal at runtime when the
-- integer is the tag's numeric id) makes the rest of the search kernel-opaque, exactly like `equal` and `case`.
@[simp] def aAssocList (k : AVal) : AVal -> AVal
  | AVal.pair (AVal.pair k' v') rest =>
    if aHasDataTagIntCmp k k' then aUnmodelled "assoc-data-tag" (AVal.pair k (AVal.pair (AVal.pair k' v') rest))
    else if aKeyEq k k' then AVal.pair k' v' else aAssocList k rest
  | AVal.pair _ rest => aAssocList k rest
  | _ => AVal.nil
@[simp] def aAssoc (k xs : AVal) : AVal :=
  if aHasNaN k then aUnmodelled "assoc-nan" (AVal.pair k xs) else aAssocList k xs
@[simp] def aMemberList (x : AVal) : AVal -> AVal
  | AVal.pair h t =>
    if aHasDataTagIntCmp x h then aUnmodelled "member-data-tag" (AVal.pair x (AVal.pair h t))
    else if aKeyEq x h then AVal.pair h t else aMemberList x t
  | _ => AVal.nil
@[simp] def aMember (x xs : AVal) : AVal :=
  if aHasNaN x then aUnmodelled "member-nan" (AVal.pair x xs) else aMemberList x xs
@[simp] def aStrLen : AVal -> AVal | AVal.str s => AVal.int (Int.ofNat s.length) | _ => AVal.err "not-str"
@[simp] def aStrAppend : AVal -> AVal -> AVal | AVal.str a, AVal.str b => AVal.str (a ++ b) | _, _ => AVal.err "not-str"
-- Runtime interns symbols from strings with ASCII-only case folding (A-Z -> a-z; bytes >= 0x80 untouched).
@[simp] def aFoldSym (s : String) : String := String.ofList (s.toList.map Char.toLower)
-- A symbol name is text: interning a byte string that is not UTF-8 is model-dependent.
@[simp] def aBytesToSym (bs : List UInt8) : AVal :=
  match aDecodeUtf8 bs with
  | some s => AVal.sym (aFoldSym s)
  | none => aUnmodelled "non-utf8-sym" (AVal.str bs)
@[simp] def aSymToStr : AVal -> AVal | AVal.sym s => AVal.str (aUtf8 s) | AVal.nil => AVal.str (aUtf8 "nil") | _ => AVal.err "not-sym"
@[simp] def aStrToSym : AVal -> AVal | AVal.str s => aBytesToSym s | _ => AVal.err "not-str"
@[simp] def aNumToStr : AVal -> AVal
  | AVal.int n => AVal.str (aUtf8 (toString n))
  | AVal.float b => aUnmodelled "number-to-string-float" (AVal.float b)
  | _ => AVal.err "not-num"
-- rt_b_substring: negative indices count from the end, both ends clamp to [0, n]; exact on every byte string.
@[simp] def aSubstring : AVal -> AVal -> AVal -> AVal
  | AVal.str s, AVal.int i, AVal.int j =>
    if !(aIsFix i && aIsFix j) then AVal.err "not-fixnum" else
    let n := Int.ofNat s.length
    let s0 := if i < 0 then i + n else i
    let s1 := if s0 < 0 then 0 else if s0 > n then n else s0
    let e0 := if j < 0 then j + n else j
    let e1 := if e0 < 0 then 0 else if e0 > n then n else e0
    if e1 <= s1 then AVal.str [] else AVal.str ((s.drop s1.toNat).take (e1 - s1).toNat)
  | _, _, _ => AVal.err "type"
-- rt_b_char_code_at (byte / char-code-at): a string and a fixnum index; a negative index counts from the end
-- once; the byte 0..255 in bounds, else a trap.
@[simp] def aCharCodeAt : AVal -> AVal -> AVal
  | AVal.str s, AVal.int i =>
    if !aIsFix i then AVal.err "not-fixnum" else
    let ridx := if i < 0 then i + Int.ofNat s.length else i
    if ridx < 0 then AVal.err "oob"
    else match s[ridx.toNat]? with
      | some b => AVal.int (Int.ofNat b.toNat)
      | none => AVal.err "oob"
  | AVal.str _, _ => AVal.err "not-fixnum"
  | _, _ => AVal.err "not-str"
-- Unsigned little-endian value of a byte list.
@[simp] def aLeNat : List UInt8 -> Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * aLeNat bs
-- rt_b_bytes_uN_at: a string, then a fixnum offset with 0 <= off and off + w <= length, else a trap.
@[simp] def aBytesLoad (w : Nat) (be : Bool) : AVal -> AVal -> AVal
  | AVal.str bs, AVal.int o =>
    if !aIsFix o then AVal.err "not-fixnum"
    else if o < 0 ∨ bs.length < o.toNat + w then AVal.err "oob"
    else
      let ws := (bs.drop o.toNat).take w
      AVal.int (Int.ofNat (aLeNat (if be then ws.reverse else ws)))
  | AVal.str _, _ => AVal.err "not-fixnum"
  | _, _ => AVal.err "not-str"
@[simp] def aBytesU16At (s o : AVal) : AVal := aBytesLoad 2 false s o
@[simp] def aBytesU32At (s o : AVal) : AVal := aBytesLoad 4 false s o
@[simp] def aBytesU56At (s o : AVal) : AVal := aBytesLoad 7 false s o
-- A value >= 2^60 is a BigInt at runtime: the model's Int is the same exact integer in [0, 2^64).
@[simp] def aBytesU64At (s o : AVal) : AVal := aBytesLoad 8 false s o
@[simp] def aBytesU16BeAt (s o : AVal) : AVal := aBytesLoad 2 true s o
@[simp] def aBytesU32BeAt (s o : AVal) : AVal := aBytesLoad 4 true s o
-- The first k little-endian bytes of n.
@[simp] def aLeBytes : Nat -> Nat -> List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: aLeBytes k (n / 256)
-- The low k bytes of an exact integer in two's complement (a BigInt contributes its low 64 bits, a fixnum
-- its sign-extended word), i.e. x mod 2^(8k).
@[simp] def aLowBytes (k : Nat) (x : Int) : List UInt8 := aLeBytes k (Int.toNat (x % ((2 : Int) ^ (8 * k))))
@[simp] def aBytesOfInt (k : Nat) : AVal -> AVal
  | AVal.int x => AVal.str (aLowBytes k x)
  | _ => AVal.err "not-num"
@[simp] def aBytesByte (x : AVal) : AVal := aBytesOfInt 1 x
@[simp] def aBytesU32 (x : AVal) : AVal := aBytesOfInt 4 x
@[simp] def aBytesU64 (x : AVal) : AVal := aBytesOfInt 8 x
abbrev aStrbufMax : Nat := 268435456
@[simp] def aIsStrbuf : AVal -> Bool | AVal.strbuf _ => true | _ => false
-- rt_w1d_strbuf_reserve: a builder whose new length stays within the cap, else a trap.
@[simp] def aStrbufAppend (bs : List UInt8) : AVal -> AVal
  | AVal.strbuf xs => if xs.length + bs.length ≤ aStrbufMax then AVal.strbuf (xs ++ bs) else AVal.err "oob"
  | _ => AVal.err "not-strbuf"
-- rt_b_strbuf_new: a fixnum capacity in [0, 2^28]; the capacity is not observable.
@[simp] def aStrbufNew : AVal -> AVal
  | AVal.int n => if 0 ≤ n ∧ n ≤ 268435456 then AVal.strbuf [] else AVal.err "oob"
  | _ => AVal.err "oob"
@[simp] def aStrbufLen : AVal -> AVal | AVal.strbuf xs => AVal.int xs.length | _ => AVal.err "not-strbuf"
@[simp] def aStrbufToStr : AVal -> AVal | AVal.strbuf xs => AVal.str xs | _ => AVal.err "not-strbuf"
-- push-byte! wraps a fixnum mod 256 like bytes-byte; the value is checked before the builder.
@[simp] def aStrbufPushByte (sb : AVal) : AVal -> AVal
  | AVal.int b => if aIsFix b then aStrbufAppend [UInt8.ofNat (Int.toNat (b % 256))] sb else AVal.err "not-num"
  | _ => AVal.err "not-num"
-- push-uN! appends the low N/8 bytes of any exact integer; a non-integer traps before the builder is read.
@[simp] def aStrbufPushWord (k : Nat) (sb : AVal) : AVal -> AVal
  | AVal.int x => aStrbufAppend (aLowBytes k x) sb
  | _ => AVal.err "not-num"
@[simp] def aStrbufPushU16 (sb x : AVal) : AVal := aStrbufPushWord 2 sb x
@[simp] def aStrbufPushU32 (sb x : AVal) : AVal := aStrbufPushWord 4 sb x
@[simp] def aStrbufPushU56 (sb x : AVal) : AVal := aStrbufPushWord 7 sb x
@[simp] def aStrbufPushU64 (sb x : AVal) : AVal := aStrbufPushWord 8 sb x
@[simp] def aStrbufPushStr (sb : AVal) : AVal -> AVal
  | AVal.str bs => aStrbufAppend bs sb
  | _ => AVal.err "not-str"
-- One reflected IEEE 802.3 CRC-32 byte step (polynomial 0xEDB88320) over Nat u32.
def aCrc32IeeeBit (c : Nat) : Nat := if c % 2 == 1 then Nat.xor (c / 2) 3988292384 else c / 2
def aCrc32IeeeByte (c : Nat) (b : UInt8) : Nat :=
  aCrc32IeeeBit (aCrc32IeeeBit (aCrc32IeeeBit (aCrc32IeeeBit
    (aCrc32IeeeBit (aCrc32IeeeBit (aCrc32IeeeBit (aCrc32IeeeBit (Nat.xor c b.toNat))))))))
def aCrc32IeeeBytes (crc : Nat) : List UInt8 -> Nat
  | [] => crc
  | b :: bs => aCrc32IeeeBytes (aCrc32IeeeByte crc b) bs
def aCrc32IeeeSlice (seed off count : Int) (bs : List UInt8) : AVal :=
  if !(aIsFix seed && aIsFix off && aIsFix count) then AVal.err "not-num"
  else if off < 0 ∨ count < 0 ∨ bs.length < off.toNat + count.toNat then AVal.err "oob"
  else
    let s32 := Int.toNat (seed % 4294967296)
    if count == 0 then AVal.int (Int.ofNat s32)
    else
      let out := Nat.xor (aCrc32IeeeBytes (Nat.xor s32 4294967295) ((bs.drop off.toNat).take count.toNat)) 4294967295
      AVal.int (Int.ofNat out)
def aCrc32IeeeStr : AVal -> AVal -> AVal -> AVal -> AVal
  | AVal.int seed, AVal.str bs, AVal.int off, AVal.int count => aCrc32IeeeSlice seed off count bs
  | _, AVal.str _, _, _ => AVal.err "not-num"
  | _, _, _, _ => AVal.err "not-str"
def aCrc32IeeeU8Vec : AVal -> AVal -> AVal -> AVal -> AVal
  | AVal.int seed, AVal.u8vec xs, AVal.int off, AVal.int count =>
    aCrc32IeeeSlice seed off count (xs.map (fun x => UInt8.ofNat (Int.toNat (aU8Wrap x))))
  | _, AVal.u8vec _, _, _ => AVal.err "not-num"
  | _, _, _, _ => AVal.err "type"
-- Canonical RFC 1950 Adler-32 state predicate: 0 <= st <= 0xFFFFFFFF and both a, b in 0..65520.
def aAdler32Canon (st : Int) : Bool :=
  aIsFix st && decide (0 ≤ st ∧ st ≤ 4294967295 ∧ st % 65536 < 65521 ∧ st / 65536 < 65521)
def aAdler32Step (a b : Nat) : List UInt8 -> Nat × Nat
  | [] => (a, b)
  | x :: xs => let a1 := (a + x.toNat) % 65521; aAdler32Step a1 ((b + a1) % 65521) xs
def aAdler32Slice (st off count : Int) (bs : List UInt8) : AVal :=
  if !(aIsFix st && aIsFix off && aIsFix count) then AVal.err "not-num"
  else if !aAdler32Canon st then AVal.err "adler32-state"
  else if off < 0 ∨ count < 0 ∨ bs.length < off.toNat + count.toNat then AVal.err "oob"
  else if count == 0 then AVal.int st
  else
    let r := aAdler32Step (st.toNat % 65536) (st.toNat / 65536) ((bs.drop off.toNat).take count.toNat)
    AVal.int (Int.ofNat (r.2 * 65536 + r.1))
def aAdler32Update : AVal -> AVal -> AVal -> AVal -> AVal
  | AVal.int st, AVal.str bs, AVal.int off, AVal.int count => aAdler32Slice st off count bs
  | AVal.int st, AVal.u8vec xs, AVal.int off, AVal.int count =>
    aAdler32Slice st off count (xs.map (fun x => UInt8.ofNat (Int.toNat (aU8Wrap x))))
  | _, AVal.str _, _, _ => AVal.err "not-num"
  | _, AVal.u8vec _, _, _ => AVal.err "not-num"
  | _, _, _, _ => AVal.err "type"
def aAdler32Combine : AVal -> AVal -> AVal -> AVal
  | AVal.int s1, AVal.int s2, AVal.int len2 =>
    if !(aIsFix s1 && aIsFix s2 && aIsFix len2) then AVal.err "not-num"
    else if !(aAdler32Canon s1 && aAdler32Canon s2) then AVal.err "adler32-state"
    else if len2 < 0 then AVal.err "adler32-len"
    else
      let rem := len2.toNat % 65521
      let a1 := s1.toNat % 65536
      let sum1 := (a1 + s2.toNat % 65536 + 65520) % 65521
      let sum2 := ((rem * a1) % 65521 + s1.toNat / 65536 + s2.toNat / 65536 + 65521 - rem) % 65521
      AVal.int (Int.ofNat (sum2 * 65536 + sum1))
  | _, _, _ => AVal.err "not-num"
-- Little-endian unsigned word loads on u8-vec (width 2, 4, or 7): checks 0 <= off and off + w <= len.
@[simp] def aU8VecLoad (w : Nat) : AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int o =>
    if !aIsFix o then AVal.err "oob"
    else if o < 0 ∨ xs.length < o.toNat + w then AVal.err "oob"
    else
      let ws := ((xs.drop o.toNat).take w).map (fun x => UInt8.ofNat (Int.toNat (aU8Wrap x)))
      AVal.int (Int.ofNat (aLeNat ws))
  | AVal.u8vec _, _ => AVal.err "oob"
  | _, _ => AVal.err "type"
@[simp] def aU8VecU16At (v o : AVal) : AVal := aU8VecLoad 2 v o
@[simp] def aU8VecU32At (v o : AVal) : AVal := aU8VecLoad 4 v o
@[simp] def aU8VecU56At (v o : AVal) : AVal := aU8VecLoad 7 v o
@[simp] def aU8VecU64At (v o : AVal) : AVal := aU8VecLoad 8 v o
-- Byte-exact string slice model (bs, base offset, length) matching rt_b_slice / slice-ref / slice-u64-at.
@[simp] def aIsSlice : AVal -> Bool | AVal.slice _ _ _ => true | _ => false
@[simp] def aSliceP : AVal -> AVal | AVal.slice _ _ _ => aTrue | _ => AVal.nil
@[simp] def aSliceLen : AVal -> AVal | AVal.slice _ _ n => AVal.int (Int.ofNat n) | _ => AVal.err "type"
@[simp] def aSliceToStr : AVal -> AVal | AVal.slice bs off n => AVal.str ((bs.drop off).take n) | _ => AVal.err "type"
@[simp] def aSlice : AVal -> AVal -> AVal -> AVal
  | s, AVal.int i, AVal.int j =>
    if !(aIsFix i && aIsFix j) then AVal.err "oob"
    else match s with
      | AVal.str bs =>
        if i < 0 || i > j || j > Int.ofNat bs.length then AVal.err "oob"
        else AVal.slice bs i.toNat (j - i).toNat
      | AVal.slice bs off n =>
        if i < 0 || i > j || j > Int.ofNat n then AVal.err "oob"
        else AVal.slice bs (off + i.toNat) (j - i).toNat
      | _ => AVal.err "type"
  | _, _, _ => AVal.err "oob"
@[simp] def aSliceRef : AVal -> AVal -> AVal
  | AVal.slice bs off n, AVal.int i =>
    if !aIsFix i then AVal.err "oob"
    else
      let j := if i < 0 then i + Int.ofNat n else i
      if j < 0 || Int.ofNat n <= j then AVal.err "oob"
      else AVal.int (Int.ofNat (bs.getD (off + j.toNat) 0).toNat)
  | AVal.slice _ _ _, _ => AVal.err "oob"
  | _, _ => AVal.err "type"
@[simp] def aSliceU64At : AVal -> AVal -> AVal
  | AVal.slice bs off n, AVal.int o =>
    if !aIsFix o then AVal.err "oob"
    else if o < 0 || n < o.toNat + 8 then AVal.err "oob"
    else AVal.int (Int.ofNat (aLeNat ((bs.drop (off + o.toNat)).take 8)))
  | AVal.slice _ _ _, _ => AVal.err "oob"
  | _, _ => AVal.err "type"
@[simp] def aSliceEq : AVal -> AVal -> AVal
  | AVal.str a, AVal.str b => aBool (decide (a = b))
  | AVal.str a, AVal.slice b o n => aBool (decide (a = (b.drop o).take n))
  | AVal.slice a o n, AVal.str b => aBool (decide ((a.drop o).take n = b))
  | AVal.slice a o1 n1, AVal.slice b o2 n2 => aBool (decide ((a.drop o1).take n1 = (b.drop o2).take n2))
  | _, _ => AVal.err "type"
-- Little-endian word stores on u8-vec (width 2, 4, or 7): validates receiver, bounds, and fixnum val.
@[simp] def aU8VecSetWord (w : Nat) : AVal -> AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int o, AVal.int x =>
    if !aIsFix o then AVal.err "oob"
    else if o < 0 ∨ xs.length < o.toNat + w then AVal.err "oob"
    else if !aIsFix x then AVal.err "not-num"
    else
      let bs := (aLowBytes w x).map (fun b => Int.ofNat b.toNat)
      AVal.u8vec (xs.take o.toNat ++ bs ++ xs.drop (o.toNat + w))
  | AVal.u8vec xs, AVal.int o, _ =>
    if !aIsFix o ∨ o < 0 ∨ xs.length < o.toNat + w then AVal.err "oob"
    else AVal.err "not-num"
  | AVal.u8vec _, _, _ => AVal.err "oob"
  | _, _, _ => AVal.err "type"
@[simp] def aU8VecSetU16 (v o x : AVal) : AVal := aU8VecSetWord 2 v o x
@[simp] def aU8VecSetU32 (v o x : AVal) : AVal := aU8VecSetWord 4 v o x
@[simp] def aU8VecSetU56 (v o x : AVal) : AVal := aU8VecSetWord 7 v o x
-- Little-endian 64-bit word store on u8-vec: checks fixnum offset bounds and stores low 8 bytes of any exact int.
@[simp] def aU8VecSetU64 : AVal -> AVal -> AVal -> AVal
  | AVal.u8vec xs, AVal.int o, AVal.int x =>
    if !aIsFix o then AVal.err "oob"
    else if o < 0 ∨ xs.length < o.toNat + 8 then AVal.err "oob"
    else
      let bs := (aLowBytes 8 x).map (fun b => Int.ofNat b.toNat)
      AVal.u8vec (xs.take o.toNat ++ bs ++ xs.drop (o.toNat + 8))
  | AVal.u8vec xs, AVal.int o, _ =>
    if !aIsFix o ∨ o < 0 ∨ xs.length < o.toNat + 8 then AVal.err "oob"
    else AVal.err "not-num"
  | AVal.u8vec _, _, _ => AVal.err "oob"
  | _, _, _ => AVal.err "type"
-- Memmove-safe bulk copy between u8-vecs: reads src before updating dst, checking both spans first.
@[simp] def aU8VecCopy : AVal -> AVal -> AVal -> AVal -> AVal -> AVal
  | AVal.u8vec ds, AVal.int doff, AVal.u8vec ss, AVal.int soff, AVal.int cnt =>
    if !(aIsFix doff && aIsFix soff && aIsFix cnt) then AVal.err "oob"
    else if doff < 0 ∨ soff < 0 ∨ cnt < 0 ∨ ds.length < doff.toNat + cnt.toNat ∨ ss.length < soff.toNat + cnt.toNat then
      AVal.err "oob"
    else if cnt == 0 then AVal.u8vec ds
    else
      let mid := ((ss.drop soff.toNat).take cnt.toNat).map aU8Wrap
      AVal.u8vec (ds.take doff.toNat ++ mid ++ ds.drop (doff.toNat + cnt.toNat))
  | AVal.u8vec _, _, AVal.u8vec _, _, _ => AVal.err "oob"
  | _, _, _, _, _ => AVal.err "type"
-- Bulk byte fill on u8-vec: validates receiver, bounds, and fixnum byte before empty-span return.
@[simp] def aU8VecFill : AVal -> AVal -> AVal -> AVal -> AVal
  | AVal.u8vec ds, AVal.int o, AVal.int cnt, AVal.int b =>
    if !(aIsFix o && aIsFix cnt) then AVal.err "oob"
    else if o < 0 ∨ cnt < 0 ∨ ds.length < o.toNat + cnt.toNat then AVal.err "oob"
    else if !aIsFix b then AVal.err "not-num"
    else if cnt == 0 then AVal.u8vec ds
    else AVal.u8vec (ds.take o.toNat ++ List.replicate cnt.toNat (aU8Wrap b) ++ ds.drop (o.toNat + cnt.toNat))
  | AVal.u8vec ds, AVal.int o, AVal.int cnt, _ =>
    if !(aIsFix o && aIsFix cnt) ∨ o < 0 ∨ cnt < 0 ∨ ds.length < o.toNat + cnt.toNat then AVal.err "oob"
    else AVal.err "not-num"
  | AVal.u8vec _, _, _, _ => AVal.err "oob"
  | _, _, _, _ => AVal.err "type"
-- Native 64-bit wrapping unsigned ALU builtins, exact UInt64 (mod 2^64) semantics.
@[simp] def aU64Mod : Int := 18446744073709551616
@[simp] def aU64OfInt (n : Int) : UInt64 := UInt64.ofNat (Int.emod n aU64Mod).toNat
@[simp] def aU64Val (u : UInt64) : AVal := AVal.int (Int.ofNat u.toNat)
@[simp] def aU64 : AVal -> AVal | AVal.int x => aU64Val (aU64OfInt x) | _ => AVal.err "not-num"
@[simp] def aU64ToI64 : AVal -> AVal
  | AVal.int x => let u := (aU64OfInt x).toNat; AVal.int (if u >= 9223372036854775808 then Int.ofNat u - aU64Mod else Int.ofNat u)
  | _ => AVal.err "not-num"
@[simp] def aU64Not : AVal -> AVal | AVal.int x => aU64Val (~~~(aU64OfInt x)) | _ => AVal.err "not-num"
@[simp] def aU64BswapU (u : UInt64) : UInt64 :=
  ((u &&& 0xFF) <<< 56) ||| (((u >>> 8) &&& 0xFF) <<< 48) ||| (((u >>> 16) &&& 0xFF) <<< 40) ||| (((u >>> 24) &&& 0xFF) <<< 32) |||
  (((u >>> 32) &&& 0xFF) <<< 24) ||| (((u >>> 40) &&& 0xFF) <<< 16) ||| (((u >>> 48) &&& 0xFF) <<< 8) ||| ((u >>> 56) &&& 0xFF)
@[simp] def aU64Bswap : AVal -> AVal | AVal.int x => aU64Val (aU64BswapU (aU64OfInt x)) | _ => AVal.err "not-num"
@[simp] def aU64Add : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a + aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Sub : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a - aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Mul : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a * aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64MulHi : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b => AVal.int (Int.ofNat (((aU64OfInt a).toNat * (aU64OfInt b).toNat) / 18446744073709551616))
  | _, _ => AVal.err "not-num"
@[simp] def aU64Div : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b => let ub := aU64OfInt b; if ub == 0 then AVal.err "div0" else aU64Val (aU64OfInt a / ub)
  | _, _ => AVal.err "not-num"
@[simp] def aU64Rem : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b => let ub := aU64OfInt b; if ub == 0 then AVal.err "div0" else aU64Val (aU64OfInt a % ub)
  | _, _ => AVal.err "not-num"
@[simp] def aU64AddCarry : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b => AVal.int (if (aU64OfInt a).toNat + (aU64OfInt b).toNat >= 18446744073709551616 then 1 else 0)
  | _, _ => AVal.err "not-num"
@[simp] def aU64SubBorrow : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b => AVal.int (if (aU64OfInt a).toNat < (aU64OfInt b).toNat then 1 else 0)
  | _, _ => AVal.err "not-num"
@[simp] def aU64And : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a &&& aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Or  : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a ||| aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Xor : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a ^^^ aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Shl : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a <<< (aU64OfInt b &&& 63)) | _, _ => AVal.err "not-num"
@[simp] def aU64Shr : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aU64Val (aU64OfInt a >>> (aU64OfInt b &&& 63)) | _, _ => AVal.err "not-num"
@[simp] def aU64Sar : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b =>
    let ua := (aU64OfInt a).toNat
    let sa : Int := if ua >= 9223372036854775808 then Int.ofNat ua - aU64Mod else Int.ofNat ua
    aU64Val (aU64OfInt (Int.fdiv sa ((2 : Int) ^ ((aU64OfInt b &&& 63).toNat))))
  | _, _ => AVal.err "not-num"
@[simp] def aU64Rotl : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b =>
    let ua := aU64OfInt a; let k := aU64OfInt b &&& 63
    aU64Val ((ua <<< k) ||| (ua >>> ((64 - k) &&& 63)))
  | _, _ => AVal.err "not-num"
@[simp] def aU64Rotr : AVal -> AVal -> AVal
  | AVal.int a, AVal.int b =>
    let ua := aU64OfInt a; let k := aU64OfInt b &&& 63
    aU64Val ((ua >>> k) ||| (ua <<< ((64 - k) &&& 63)))
  | _, _ => AVal.err "not-num"
@[simp] def aU64Eq : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (aU64OfInt a == aU64OfInt b) | _, _ => AVal.err "not-num"
@[simp] def aU64Lt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide ((aU64OfInt a).toNat < (aU64OfInt b).toNat)) | _, _ => AVal.err "not-num"
@[simp] def aU64Le : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide ((aU64OfInt a).toNat <= (aU64OfInt b).toNat)) | _, _ => AVal.err "not-num"
@[simp] def aU64Gt : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide ((aU64OfInt a).toNat > (aU64OfInt b).toNat)) | _, _ => AVal.err "not-num"
@[simp] def aU64Ge : AVal -> AVal -> AVal | AVal.int a, AVal.int b => aBool (decide ((aU64OfInt a).toNat >= (aU64OfInt b).toNat)) | _, _ => AVal.err "not-num"
-- 64-bit bitops matching rt_b_i64_bit_raw / rt_b_i64_{popcnt,ctz,clz}: accept [-2^63, 2^64 - 1], ctz/clz 0 = 64.
def aBitInRange (x : Int) : Bool := decide (-9223372036854775808 <= x && x <= 18446744073709551615)
def aPopcntLoop (u : UInt64) : Nat -> Nat -> Nat
  | 0, acc => acc
  | k + 1, acc => aPopcntLoop (u >>> 1) k (acc + (u &&& 1).toNat)
def aCtzLoop (u : UInt64) : Nat -> Nat -> Nat
  | 0, acc => acc
  | k + 1, acc => if (u &&& 1) == 1 then acc else aCtzLoop (u >>> 1) k (acc + 1)
def aClzLoop (u : UInt64) : Nat -> Nat -> Nat
  | 0, acc => acc
  | k + 1, acc => if ((u >>> 63) &&& 1) == 1 then acc else aClzLoop (u <<< 1) k (acc + 1)
@[simp] def aI64Popcnt : AVal -> AVal
  | AVal.int x => if aBitInRange x then AVal.int (Int.ofNat (aPopcntLoop (aU64OfInt x) 64 0)) else aUnmodelled "i64-popcnt-range" (AVal.int x)
  | v => aUnmodelled "i64-popcnt-type" v
@[simp] def aI64Ctz : AVal -> AVal
  | AVal.int x => if aBitInRange x then AVal.int (Int.ofNat (aCtzLoop (aU64OfInt x) 64 0)) else aUnmodelled "i64-ctz-range" (AVal.int x)
  | v => aUnmodelled "i64-ctz-type" v
@[simp] def aI64Clz : AVal -> AVal
  | AVal.int x => if aBitInRange x then AVal.int (Int.ofNat (aClzLoop (aU64OfInt x) 64 0)) else aUnmodelled "i64-clz-range" (AVal.int x)
  | v => aUnmodelled "i64-clz-type" v
-- Generic vector fill matching rt_b_vec_make: requires fixnum length in [0, 33554432].
@[simp] def aVecMake : AVal -> AVal -> AVal
  | AVal.int n, fill =>
    if !(aIsFix n) then aUnmodelled "vec-make-type" (AVal.pair (AVal.int n) fill)
    else if n < 0 || n > 33554432 then aUnmodelled "vec-make-range" (AVal.pair (AVal.int n) fill)
    else AVal.vec (List.replicate n.toNat fill)
  | n, fill => aUnmodelled "vec-make-type" (AVal.pair n fill)
-- Raw little-endian byte extraction from typed vectors matching rt_b_bytes_from_tvec (max 64 MiB).
def aDropExact {α : Type} : Nat -> List α -> Option (List α)
  | 0, xs => some xs
  | _ + 1, [] => none
  | k + 1, _ :: xs => aDropExact k xs
def aTakeExactBytesAcc {α : Type} (enc : α -> List UInt8) : Nat -> List α -> List UInt8 -> Option (List UInt8)
  | 0, _, acc => some acc.reverse
  | _ + 1, [], _ => none
  | k + 1, x :: xs, acc => aTakeExactBytesAcc enc k xs (List.reverseAux (enc x) acc)
def aTakeExactBytes {α : Type} (enc : α -> List UInt8) (k : Nat) (xs : List α) : Option (List UInt8) :=
  aTakeExactBytesAcc enc k xs []
def aTvecSliceBytes {α : Type} (elemBytes : Nat) (xs : List α) (s cnt : Int) (enc : α -> List UInt8) (raw : AVal) : AVal :=
  if !(aIsFix s && aIsFix cnt) || s < 0 || cnt < 0 || cnt.toNat * elemBytes > 67108864 then aUnmodelled "bytes-from-tvec-oob" raw
  else match aDropExact s.toNat xs with
    | none => aUnmodelled "bytes-from-tvec-oob" raw
    | some tail => match aTakeExactBytes enc cnt.toNat tail with
      | none => aUnmodelled "bytes-from-tvec-oob" raw
      | some out => AVal.str out
@[simp] def aBytesFromTvec : AVal -> AVal -> AVal -> AVal
  | AVal.u8vec bs, AVal.int s, AVal.int cnt => aTvecSliceBytes 1 bs s cnt (fun x => aLowBytes 1 x) (AVal.pair (AVal.u8vec bs) (AVal.pair (AVal.int s) (AVal.int cnt)))
  | AVal.i32vec xs, AVal.int s, AVal.int cnt => aTvecSliceBytes 4 xs s cnt (fun x => aLowBytes 4 x) (AVal.pair (AVal.i32vec xs) (AVal.pair (AVal.int s) (AVal.int cnt)))
  | AVal.i64vec xs, AVal.int s, AVal.int cnt => aTvecSliceBytes 8 xs s cnt (fun x => aLowBytes 8 x) (AVal.pair (AVal.i64vec xs) (AVal.pair (AVal.int s) (AVal.int cnt)))
  | AVal.f32vec xs, AVal.int s, AVal.int cnt => aTvecSliceBytes 4 xs s cnt (fun x => aLeBytes 4 x.toNat) (AVal.pair (AVal.f32vec xs) (AVal.pair (AVal.int s) (AVal.int cnt)))
  | AVal.f64vec xs, AVal.int s, AVal.int cnt => aTvecSliceBytes 8 xs s cnt (fun x => aLeBytes 8 x.toNat) (AVal.pair (AVal.f64vec xs) (AVal.pair (AVal.int s) (AVal.int cnt)))
  | AVal.u8vec bs, s, cnt => aUnmodelled "bytes-from-tvec-oob" (AVal.pair (AVal.u8vec bs) (AVal.pair s cnt))
  | AVal.i32vec xs, s, cnt => aUnmodelled "bytes-from-tvec-oob" (AVal.pair (AVal.i32vec xs) (AVal.pair s cnt))
  | AVal.i64vec xs, s, cnt => aUnmodelled "bytes-from-tvec-oob" (AVal.pair (AVal.i64vec xs) (AVal.pair s cnt))
  | AVal.f32vec xs, s, cnt => aUnmodelled "bytes-from-tvec-oob" (AVal.pair (AVal.f32vec xs) (AVal.pair s cnt))
  | AVal.f64vec xs, s, cnt => aUnmodelled "bytes-from-tvec-oob" (AVal.pair (AVal.f64vec xs) (AVal.pair s cnt))
  | v, s, cnt => aUnmodelled "bytes-from-tvec-type" (AVal.pair v (AVal.pair s cnt))
@[simp] def aLen : AVal -> AVal
  | AVal.str s => AVal.int (Int.ofNat s.length)
  | AVal.slice _ _ n => AVal.int (Int.ofNat n)
  | AVal.vec xs => AVal.int xs.length
  | AVal.rawStruct _ _ fs => AVal.int (fs.length + 1)
  | AVal.i64vec xs => AVal.int xs.length
  | AVal.f64vec xs => AVal.int xs.length
  | AVal.f32vec xs => AVal.int xs.length
  | AVal.i32vec xs => AVal.int xs.length
  | AVal.u8vec xs => AVal.int xs.length
  | AVal.map kvs => AVal.int kvs.length
  | AVal.pair h t => AVal.int (aLenAcc (AVal.pair h t) 0)
  | AVal.nil => AVal.int 0
  | _ => AVal.err "type"
@[simp] def aAt : AVal -> AVal -> AVal
  | AVal.vec xs, AVal.int i => aVecRef (AVal.vec xs) (AVal.int i)
  | AVal.rawStruct k tag fs, AVal.int i => aVecRef (AVal.rawStruct k tag fs) (AVal.int i)
  | AVal.i64vec xs, AVal.int i => aI64VecRef (AVal.i64vec xs) (AVal.int i)
  | AVal.f64vec xs, AVal.int i => aF64VecRef (AVal.f64vec xs) (AVal.int i)
  | AVal.f32vec xs, AVal.int i => aF32VecRef (AVal.f32vec xs) (AVal.int i)
  | AVal.i32vec xs, AVal.int i => aI32VecRef (AVal.i32vec xs) (AVal.int i)
  | AVal.u8vec xs, AVal.int i => aU8VecRef (AVal.u8vec xs) (AVal.int i)
  | AVal.str s, AVal.int i => aCharCodeAt (AVal.str s) (AVal.int i)
  | AVal.pair h t, AVal.int i => aNth (AVal.int i) (AVal.pair h t)
  | AVal.nil, AVal.int _ => AVal.nil
-- Map indexing differs across runtimes. Preserve both operands in the model-dependent result.
  | AVal.map kvs, k => aUnmodelled "at-map" (AVal.pair (AVal.map kvs) k)
  | x, i => aUnmodelled "at-type" (AVal.pair x i)
@[simp] def aPut : AVal -> AVal -> AVal -> AVal
  | AVal.map kvs, k, v => aMapPut (AVal.map kvs) k v
  | AVal.vec xs, AVal.int i, v => aVecSet (AVal.vec xs) (AVal.int i) v
  | AVal.rawStruct k tag fs, i, v => aVecSet (AVal.rawStruct k tag fs) i v
  | AVal.i64vec xs, AVal.int i, v => aI64VecSet (AVal.i64vec xs) (AVal.int i) v
  | AVal.f64vec xs, AVal.int i, v => aF64VecSet (AVal.f64vec xs) (AVal.int i) v
  | AVal.f32vec xs, AVal.int i, v => aF32VecSet (AVal.f32vec xs) (AVal.int i) v
  | AVal.i32vec xs, AVal.int i, v => aI32VecSet (AVal.i32vec xs) (AVal.int i) v
  | AVal.u8vec xs, AVal.int i, v => aU8VecSet (AVal.u8vec xs) (AVal.int i) v
  | x, k, v => aUnmodelled "put-type" (AVal.pair x (AVal.pair k v))
-- Runtime printer (str of compound values). Escapes only \t \n \r " \ inside strings; (quote x) prints as 'x;
-- vectors print without a fixed depth cutoff (bounded by runtime stack trap); typed vectors / maps print as #<kind:N>.
@[simp] def aEscList : List Char -> List Char
  | [] => []
  | c :: t => (if c = '\n' then ['\\', 'n'] else if c = '\t' then ['\\', 't'] else if c = '\r' then ['\\', 'r'] else if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else [c]) ++ aEscList t
@[simp] def aIsQuoteSym : AVal -> Bool | AVal.sym s => decide (s = "quote") | _ => false
-- Symbols print as their name unless the plain name would not read back (empty, nil, integer-like, ".", leading #, ASCII A-Z, or any of whitespace ( ) ; ' " ` , | \): then |name| with | and \ escaped.
@[simp] def aSymBadChar (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '(' || c = ')' || c = ';' || c = '\'' || c = '"' || c = '`' || c = ',' || c = '|' || c = '\\' || (decide ('A' ≤ c) && decide (c ≤ 'Z'))
@[simp] def aAllDigits : List Char -> Bool
  | [] => true
  | c :: t => decide ('0' ≤ c) && decide (c ≤ '9') && aAllDigits t
@[simp] def aIntLike : List Char -> Bool
  | [] => false
  | c :: t => if c = '-' then (!t.isEmpty && aAllDigits t) else aAllDigits (c :: t)
-- f64-literal-like names ([+-]? D+ (. D+)? ([eE] [+-]? D+)? with a fraction or exponent) also print as |name|: the readers turn them into floats.
@[simp] def aSpanDig : List Char -> Nat × List Char
  | [] => (0, [])
  | c :: t => if decide ('0' ≤ c) && decide (c ≤ '9') then ((aSpanDig t).1 + 1, (aSpanDig t).2) else (0, c :: t)
@[simp] def aSkipSign : List Char -> List Char
  | [] => []
  | c :: t => if c = '-' || c = '+' then t else c :: t
@[simp] def aFloatTail (hasFrac : Bool) : List Char -> Bool
  | [] => hasFrac
  | c :: t => if c = 'e' || c = 'E' then (decide (0 < (aSpanDig (aSkipSign t)).1) && (aSpanDig (aSkipSign t)).2.isEmpty) else false
@[simp] def aFloatFrac : List Char -> Bool
  | '.' :: t => decide (0 < (aSpanDig t).1) && aFloatTail true (aSpanDig t).2
  | l => aFloatTail false l
@[simp] def aFloatLike (l : List Char) : Bool := decide (0 < (aSpanDig (aSkipSign l)).1) && aFloatFrac (aSpanDig (aSkipSign l)).2
@[simp] def aSymNeedsBar (s : String) : Bool := s.isEmpty || decide (s = "nil") || decide (s = ".") || decide (s.toList.head? = some '#') || aIntLike s.toList || aFloatLike s.toList || s.toList.any aSymBadChar
@[simp] def aBarEsc : List Char -> List Char
  | [] => []
  | c :: t => (if c = '|' then ['\\', '|'] else if c = '\\' then ['\\', '\\'] else [c]) ++ aBarEsc t
@[simp] def aSymRepr (s : String) : String := if aSymNeedsBar s then "|" ++ String.ofList (aBarEsc s.toList) ++ "|" else s
mutual
@[simp] def aHasUnprintable : AVal -> Bool
  | .float _ => true
  | .err _ => true
  | .strbuf _ => true
  | .slice _ _ _ => true
  | .str s => (aDecodeUtf8 s).isNone
  | .pair a b => aHasUnprintable a || aHasUnprintable b
  | .vec xs => aHasUnprintableList xs
  | .rawStruct k _ xs => k == 1 || aHasUnprintableList xs
  | _ => false
@[simp] def aHasUnprintableList : List AVal -> Bool
  | [] => false
  | x :: xs => aHasUnprintable x || aHasUnprintableList xs
end
mutual
@[simp] def aPrint : AVal -> String
  | .nil => "nil"
  | .int n => toString n
  | .float _ => "#<float>"
  | .str s => match aDecodeUtf8 s with | some t => "\"" ++ String.ofList (aEscList t.toList) ++ "\"" | none => "#<bytes>"
  | .sym s => aSymRepr s
  | .pair (.sym "quote") (.pair x .nil) => "'" ++ aPrint x
  | .pair h t => "(" ++ aPrint h ++ aPrintTail t ++ ")"
  | .vec xs => "#(" ++ aPrintItems xs ++ ")"
  | .rawStruct _ tag xs => "#(" ++ aSymRepr tag ++ aPrintItemsTail xs ++ ")"
  | .i64vec xs => "#<i64-vec:" ++ toString xs.length ++ ">"
  | .f64vec xs => "#<f64-vec:" ++ toString xs.length ++ ">"
  | .f32vec xs => "#<f32-vec:" ++ toString xs.length ++ ">"
  | .i32vec xs => "#<i32-vec:" ++ toString xs.length ++ ">"
  | .u8vec xs => "#<u8-vec:" ++ toString xs.length ++ ">"
  | .map kvs => "#<map:" ++ toString kvs.length ++ ">"
  | .err _ => "#<err>"
  | .strbuf _ => "#<strbuf>"
  | .slice _ _ _ => "#<slice>"
@[simp] def aPrintTail : AVal -> String
  | .nil => ""
  | .pair h t => " " ++ aPrint h ++ aPrintTail t
  | x => " . " ++ aPrint x
@[simp] def aPrintItems : List AVal -> String
  | [] => ""
  | x :: xs => aPrint x ++ aPrintItemsTail xs
@[simp] def aPrintItemsTail : List AVal -> String
  | [] => ""
  | x :: xs => " " ++ aPrint x ++ aPrintItemsTail xs
end
@[simp] def aStr : AVal -> AVal
  | AVal.str s => AVal.str s
  | AVal.sym s => AVal.str (aUtf8 s)
  | AVal.int n => AVal.str (aUtf8 (toString n))
  | AVal.nil => AVal.str (aUtf8 "nil")
  | v => if aHasUnprintable v then aUnmodelled "str" v else AVal.str (aUtf8 (aPrint v))
@[simp] def aSym : AVal -> AVal
  | AVal.sym s => AVal.sym s
  | AVal.str s => aBytesToSym s
  | _ => AVal.err "type"
-- Runtime integer parse (int / string-to-number on strings): skip leading ASCII blanks (9 10 13 32 only),
-- optional single '+'/'-', then the maximal run of ASCII digits (value 0 if none); trailing text ignored; arbitrary precision.
@[simp] def aSkipWs : List UInt8 -> List UInt8
  | c :: t => if c = 32 || c = 10 || c = 13 || c = 9 then aSkipWs t else c :: t
  | [] => []
@[simp] def aDigitsAcc : List UInt8 -> Int -> Int
  | c :: t, acc => if 48 <= c.toNat && c.toNat <= 57 then aDigitsAcc t (acc * 10 + Int.ofNat (c.toNat - 48)) else acc
  | [], acc => acc
@[simp] def aParseIntChars : List UInt8 -> Int
  | 45 :: t => - aDigitsAcc t 0
  | 43 :: t => aDigitsAcc t 0
  | t => aDigitsAcc t 0
@[simp] def aInt : AVal -> AVal
  | AVal.int n => AVal.int n
  | AVal.str s => AVal.int (aParseIntChars (aSkipWs s))
  | AVal.float b => aUnmodelled "int-float" (AVal.float b)
  | _ => AVal.err "not-num"

@[simp] def aUnboxInt : AVal -> Int | AVal.int n => n | _ => 0
@[simp] def aUnboxStr : AVal -> List UInt8 | AVal.str s => s | _ => []
@[simp] def aUnboxBool : AVal -> Bool | AVal.nil => false | _ => true
@[simp] def aIntPred (p : Int -> Bool) : AVal -> Bool
  | AVal.int n => p n
  | _ => false
@[simp] def aFix61Pred (p : Int -> Bool) : AVal -> Bool
  | AVal.int n => decide (-1152921504606846976 ≤ n ∧ n ≤ 1152921504606846975) && p n
  | _ => false
@[simp] def aStrPred (p : List UInt8 -> Bool) : AVal -> Bool
  | AVal.str s => p s
  | _ => false
@[simp] def aSymPred (p : AVal -> Bool) : AVal -> Bool
  | AVal.sym s => p (AVal.sym s)
  | _ => false
theorem aIntPred_unbox (p : Int -> Bool) (v : AVal) (h : aIntPred p v = true) :
    p (aUnboxInt v) = true := by
  cases v <;> simp [aIntPred, aUnboxInt] at h ⊢; exact h
theorem aFix61Pred_unbox (p : Int -> Bool) (v : AVal) (h : aFix61Pred p v = true) :
    p (aUnboxInt v) = true := by
  cases v <;> simp [aFix61Pred, aUnboxInt] at h ⊢; exact h.2
theorem aFix61Pred_in61 (p : Int -> Bool) (v : AVal) (h : aFix61Pred p v = true) :
    aIn61 v = true := by
  cases v <;> simp [aFix61Pred, aIn61] at h ⊢; exact h.1
theorem aStrPred_unbox (p : List UInt8 -> Bool) (v : AVal) (h : aStrPred p v = true) :
    p (aUnboxStr v) = true := by
  cases v <;> simp [aStrPred, aUnboxStr] at h ⊢; exact h
theorem aSymPred_val (p : AVal -> Bool) (v : AVal) (h : aSymPred p v = true) :
    p v = true := by
  cases v <;> simp [aSymPred] at h ⊢; exact h
@[simp] theorem aIntPred_noErr (p : Int -> Bool) (e : String) : aIntPred p (AVal.err e) = false := rfl
@[simp] theorem aFix61Pred_noErr (p : Int -> Bool) (e : String) : aFix61Pred p (AVal.err e) = false := rfl
@[simp] theorem aStrPred_noErr (p : List UInt8 -> Bool) (e : String) : aStrPred p (AVal.err e) = false := rfl
@[simp] theorem aSymPred_noErr (p : AVal -> Bool) (e : String) : aSymPred p (AVal.err e) = false := rfl
@[simp] def aAllList (P : AVal -> Bool) : AVal -> Bool
  | AVal.nil => true
  | AVal.pair h t => P h && aAllList P t
  | _ => false
@[simp] def aAllElems (P : AVal -> Bool) : List AVal -> Bool
  | [] => true
  | x :: xs => P x && aAllElems P xs
@[simp] def aAllVec (P : AVal -> Bool) : AVal -> Bool
  | AVal.vec xs => aAllElems P xs
  | _ => false
@[simp] def aAllMapPairs (P : AVal -> Bool) : List (AVal × AVal) -> Bool
  | [] => true
  | (_, v) :: rest => P v && aAllMapPairs P rest
@[simp] def aAllMapVals (P : AVal -> Bool) : AVal -> Bool
  | AVal.map kvs => aAllMapPairs P kvs
  | _ => false
mutual
@[simp] def aAllPvecTrie (P : AVal -> Bool) : Nat -> AVal -> Bool
  | 0, AVal.vec xs => aAllElems P xs
  | _ + 1, AVal.nil => true
  | k + 1, AVal.vec xs => aAllPvecNode P k xs
  | _, _ => false
@[simp] def aAllPvecNode (P : AVal -> Bool) (k : Nat) : List AVal -> Bool
  | [] => true
  | AVal.nil :: rest => aAllPvecNode P k rest
  | node :: rest => aAllPvecTrie P k node && aAllPvecNode P k rest
end
@[simp] def aAllPvec (P : AVal -> Bool) : AVal -> Bool
  | AVal.vec [AVal.sym "__pvec", AVal.int cnt, AVal.int sh, root, AVal.vec tail] =>
    let toff : Int := if cnt < 32 then 0 else ((cnt - 1) / 32) * 32
    let tlen : Nat := (cnt - toff).toNat
    aIsPvec (AVal.vec [AVal.sym "__pvec", AVal.int cnt, AVal.int sh, root, AVal.vec tail]) &&
    aAllElems P (tail.take tlen) &&
    (match root with | AVal.nil => decide (toff = 0) | _ => aAllPvecTrie P (sh.toNat / 5) root)
  | _ => false
theorem aLenAcc_shift : ∀ (xs : AVal) (n : Int), aLenAcc xs n = aLenAcc xs 0 + n
  | AVal.pair _ t, n => by simp only [aLenAcc]; rw [aLenAcc_shift t (n + 1), aLenAcc_shift t (0 + 1)]; omega
  | AVal.nil, n => by simp [aLenAcc]
  | AVal.int _, n => by simp [aLenAcc]
  | AVal.float _, n => by simp [aLenAcc]
  | AVal.str _, n => by simp [aLenAcc]
  | AVal.sym _, n => by simp [aLenAcc]
  | AVal.vec _, n => by simp [aLenAcc]
  | AVal.rawStruct _ _ _, n => by simp [aLenAcc]
  | AVal.i64vec _, n => by simp [aLenAcc]
  | AVal.f64vec _, n => by simp [aLenAcc]
  | AVal.f32vec _, n => by simp [aLenAcc]
  | AVal.i32vec _, n => by simp [aLenAcc]
  | AVal.u8vec _, n => by simp [aLenAcc]
  | AVal.map _, n => by simp [aLenAcc]
  | AVal.err _, n => by simp [aLenAcc]
  | AVal.strbuf _, n => by simp [aLenAcc]
  | AVal.slice _ _ _, n => by simp [aLenAcc]
theorem aAllList_car (P : AVal -> Bool) (xs : AVal)
    (h : aAllList P xs = true) (hne : xs ≠ AVal.nil) : P (aCar xs) = true := by
  cases xs with
  | nil => exact absurd rfl hne
  | pair hd tl => simp [aAllList, aCar] at h ⊢; exact h.1
  | _ => simp [aAllList] at h
@[simp] theorem aAllList_cdr (P : AVal -> Bool) (xs : AVal)
    (h : aAllList P xs = true) : aAllList P (aCdr xs) = true := by
  cases xs with
  | nil => simp [aCdr, aAllList]
  | pair hd tl => simp [aAllList, aCdr] at h ⊢; exact h.2
  | _ => simp [aAllList] at h
@[simp] theorem aAllList_cons (P : AVal -> Bool) (h t : AVal)
    (hh : P h = true) (ht : aAllList P t = true) : aAllList P (aCons h t) = true := by
  simp [aCons, aAllList, hh, ht]
theorem aAllList_headOr (P : AVal -> Bool) (xs d : AVal)
    (h : aAllList P xs = true) (hd : P d = true) : P (aListHeadOr xs d) = true := by
  cases xs with
  | nil => simp [aListHeadOr, hd]
  | pair h0 t0 => simp [aAllList, aListHeadOr] at h ⊢; exact h.1
  | _ => simp [aAllList] at h
theorem aAllList_nthNat (P : AVal -> Bool) (n : Nat) (xs : AVal)
    (h : aAllList P xs = true) (hbd : Int.ofNat n < aLenAcc xs 0) :
    P (aNthNat n xs) = true := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | pair hd tl => simp [aAllList, aNthNat] at h ⊢; exact h.1
    | nil => simp [aLenAcc] at hbd
    | _ => simp [aAllList] at h
  | succ k ih =>
    cases xs with
    | pair hd tl =>
      simp only [aAllList, Bool.and_eq_true] at h
      simp only [aNthNat]
      apply ih tl h.2
      simp only [aLenAcc] at hbd
      rw [aLenAcc_shift tl (0 + 1)] at hbd
      have hk : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      omega
    | nil => simp [aLenAcc] at hbd; omega
    | _ => simp [aAllList] at h
theorem aAllList_nth (P : AVal -> Bool) (i : Int) (xs : AVal)
    (h : aAllList P xs = true) (hlo : 0 ≤ i) (hhi : i < aLenAcc xs 0) :
    P (aNth (AVal.int i) xs) = true := by
  simp only [aNth, Int.not_lt.mpr hlo, ↓reduceIte]
  have heq : Int.ofNat i.toNat = i := Int.toNat_of_nonneg hlo
  exact aAllList_nthNat P i.toNat xs h (by rw [heq]; exact hhi)
theorem aAllList_append (P : AVal -> Bool) : ∀ (xs ys : AVal),
    aAllList P xs = true → aAllList P ys = true → aAllList P (aAppend xs ys) = true
  | AVal.nil, ys, _, hy => by simp [aAppend, hy]
  | AVal.pair h t, ys, hx, hy => by
    simp only [aAllList, Bool.and_eq_true] at hx
    simp only [aAppend, aAllList, Bool.and_eq_true]
    exact ⟨hx.1, aAllList_append P t ys hx.2 hy⟩
  | AVal.int _, _, hx, _ => by simp [aAllList] at hx
  | AVal.float _, _, hx, _ => by simp [aAllList] at hx
  | AVal.str _, _, hx, _ => by simp [aAllList] at hx
  | AVal.sym _, _, hx, _ => by simp [aAllList] at hx
  | AVal.vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.rawStruct _ _ _, _, hx, _ => by simp [aAllList] at hx
  | AVal.i64vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.f64vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.f32vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.i32vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.u8vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.map _, _, hx, _ => by simp [aAllList] at hx
  | AVal.err _, _, hx, _ => by simp [aAllList] at hx
  | AVal.strbuf _, _, hx, _ => by simp [aAllList] at hx
  | AVal.slice _ _ _, _, hx, _ => by simp [aAllList] at hx
theorem aAllList_revAcc (P : AVal -> Bool) : ∀ (xs acc : AVal),
    aAllList P xs = true → aAllList P acc = true → aAllList P (aRevAcc xs acc) = true
  | AVal.nil, acc, _, ha => by simp [aRevAcc, ha]
  | AVal.pair h t, acc, hx, ha => by
    simp only [aAllList, Bool.and_eq_true] at hx
    simp only [aRevAcc]
    exact aAllList_revAcc P t (AVal.pair h acc) hx.2 (by simp [aAllList, hx.1, ha])
  | AVal.int _, _, hx, _ => by simp [aAllList] at hx
  | AVal.float _, _, hx, _ => by simp [aAllList] at hx
  | AVal.str _, _, hx, _ => by simp [aAllList] at hx
  | AVal.sym _, _, hx, _ => by simp [aAllList] at hx
  | AVal.vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.rawStruct _ _ _, _, hx, _ => by simp [aAllList] at hx
  | AVal.i64vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.f64vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.f32vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.i32vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.u8vec _, _, hx, _ => by simp [aAllList] at hx
  | AVal.map _, _, hx, _ => by simp [aAllList] at hx
  | AVal.err _, _, hx, _ => by simp [aAllList] at hx
  | AVal.strbuf _, _, hx, _ => by simp [aAllList] at hx
  | AVal.slice _ _ _, _, hx, _ => by simp [aAllList] at hx
@[simp] theorem aAllList_reverse (P : AVal -> Bool) (xs : AVal)
    (hx : aAllList P xs = true) : aAllList P (aReverse xs) = true :=
  aAllList_revAcc P xs AVal.nil hx rfl
theorem aAllElems_getElemOpt (P : AVal -> Bool) (xs : List AVal) (n : Nat) (x : AVal)
    (h : aAllElems P xs = true) (hg : xs[n]? = some x) : P x = true := by
  induction xs generalizing n with
  | nil => simp at hg
  | cons hd tl ih =>
    simp only [aAllElems, Bool.and_eq_true] at h
    cases n with
    | zero => simp at hg; subst hg; exact h.1
    | succ k => simp at hg; exact ih k h.2 hg
theorem aAllElems_set (P : AVal -> Bool) (xs : List AVal) (n : Nat) (x : AVal)
    (h : aAllElems P xs = true) (hx : P x = true) : aAllElems P (xs.set n x) = true := by
  induction xs generalizing n with
  | nil => simp
  | cons hd tl ih =>
    simp only [aAllElems, Bool.and_eq_true] at h
    cases n with
    | zero => simp [aAllElems, hx, h.2]
    | succ k => simp [aAllElems, h.1, ih k h.2]
theorem aAllVec_ref (P : AVal -> Bool) (v : AVal) (i : Int)
    (hv : aAllVec P v = true) (hnoerr : ∀ e, P (AVal.err e) = false)
    (hlo : 0 ≤ i) (hhi : i < aUnboxInt (aVecLen v)) :
    P (aVecRef v (AVal.int i)) = true := by
  cases v with
  | vec xs =>
    simp only [aAllVec] at hv
    simp only [aVecLen, aUnboxInt] at hhi
    have hlt : i.toNat < xs.length := by omega
    have hget : xs[i.toNat]? = some xs[i.toNat] := List.getElem?_eq_getElem hlt
    have hp : P xs[i.toNat] = true := aAllElems_getElemOpt P xs i.toNat xs[i.toNat] hv hget
    simp only [aVecRef, Int.not_lt.mpr hlo, ↓reduceIte, hget]
    generalize hxv : xs[i.toNat] = x at hp ⊢
    cases x with
    | err e => rw [hnoerr e] at hp; contradiction
    | _ => exact hp
  | _ => simp [aAllVec] at hv
theorem aAllVec_getOr (P : AVal -> Bool) (v d : AVal) (i : Int)
    (hv : aAllVec P v = true) (hd : P d = true) (hnoerr : ∀ e, P (AVal.err e) = false) :
    P (aVecGetOr v (AVal.int i) d) = true := by
  cases v with
  | vec xs =>
    simp only [aAllVec] at hv
    simp only [aVecGetOr]
    generalize hr : (if i < 0 then i + Int.ofNat xs.length else i) = ridx
    by_cases hneg : ridx < 0
    case pos => simp [hneg, hd]
    case neg =>
      simp only [hneg, ↓reduceIte]
      cases hget : xs[ridx.toNat]? with
      | none => exact hd
      | some x =>
        have hp : P x = true := aAllElems_getElemOpt P xs _ x hv hget
        cases x with
        | err e => rw [hnoerr e] at hp; contradiction
        | _ => exact hp
  | _ => simp [aAllVec] at hv
theorem aAllVec_set (P : AVal -> Bool) (v x : AVal) (i : Int)
    (hv : aAllVec P v = true) (hx : P x = true)
    (hlo : 0 ≤ i) (hhi : i < aUnboxInt (aVecLen v)) :
    aAllVec P (aVecSet v (AVal.int i) x) = true := by
  cases v with
  | vec xs =>
    simp only [aAllVec] at hv
    simp only [aVecLen, aUnboxInt] at hhi
    have hnotlt : ¬ (i < 0) := by omega
    have hnotge : ¬ (i ≥ Int.ofNat xs.length) := by rw [Int.ofNat_eq_natCast]; omega
    simp only [aVecSet, hnotlt, hnotge, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, aAllVec]
    exact aAllElems_set P xs _ x hv hx
  | _ => simp [aAllVec] at hv
theorem aVecLen_set_vec (P : AVal -> Bool) (v x : AVal) (i : Int)
    (hv : aAllVec P v = true)
    (hlo : 0 ≤ i) (hhi : i < aUnboxInt (aVecLen v)) :
    aVecLen (aVecSet v (AVal.int i) x) = aVecLen v := by
  cases v with
  | vec xs =>
    simp only [aVecLen, aUnboxInt] at hhi
    have hnotlt : ¬ (i < 0) := by omega
    have hnotge : ¬ (i ≥ Int.ofNat xs.length) := by rw [Int.ofNat_eq_natCast]; omega
    simp only [aVecSet, hnotlt, hnotge, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, aVecLen, List.length_set]
  | _ => simp [aAllVec] at hv
theorem aMapHasList_remove_imp (k x : AVal) (kvs : List (AVal × AVal))
    (h : aMapHasList x (aMapRemoveList k kvs) = true) : aMapHasList x kvs = true := by
  induction kvs with
  | nil => simp [aMapRemoveList, aMapHasList] at h
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aMapRemoveList] at h
    split at h
    case isTrue => simp only [aMapHasList]; split; rfl; exact ih h
    case isFalse =>
      simp only [aMapHasList] at h ⊢
      split at h
      case isTrue heq => simp [-aKeyEq, heq]
      case isFalse hne => simp [-aKeyEq, hne]; exact ih h
theorem aMapNoDupList_remove (k : AVal) (kvs : List (AVal × AVal))
    (hnd : aMapNoDupList kvs = true) : aMapNoDupList (aMapRemoveList k kvs) = true := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aMapNoDupList, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [aMapRemoveList]
    split
    case isTrue => exact ih hnd.2
    case isFalse =>
      simp only [aMapNoDupList, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ih hnd.2⟩
      cases hh : aMapHasList k1 (aMapRemoveList k tl) with
      | false => rfl
      | true => have := aMapHasList_remove_imp k k1 tl hh; rw [hnd.1] at this; contradiction
theorem aKeyEq_sym_iff (s : String) (k : AVal) : aKeyEq (AVal.sym s) k = true ↔ k = AVal.sym s := by
  cases k <;> simp [aKeyEq, aValEq]; exact eq_comm
theorem aKeyEq_sym_disjoint (s1 s2 : String) (hne : s1 ≠ s2) :
    aKeysDisjoint (AVal.sym s1) (AVal.sym s2) := by
  refine ⟨by simp [aKeyEq]; exact Ne.symm hne, fun k hk => ?_⟩
  rw [aKeyEq_sym_iff] at hk; subst hk; simp [aKeyEq]; exact Ne.symm hne
theorem aMapHasList_remove_sym_self (s : String) (kvs : List (AVal × AVal)) :
    aMapHasList (AVal.sym s) (aMapRemoveList (AVal.sym s) kvs) = false := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aMapRemoveList]
    cases hk : aKeyEq (AVal.sym s) k1 with
    | true => exact ih
    | false => simp [-aKeyEq, aMapHasList, hk, ih]
theorem aMapRemoveList_len_not_has (k : AVal) (kvs : List (AVal × AVal))
    (h : aMapHasList k kvs = false) : (aMapRemoveList k kvs).length = kvs.length := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aMapHasList] at h
    cases hk : aKeyEq k k1 with
    | true => simp [-aKeyEq, hk] at h
    | false => simp [-aKeyEq, hk] at h; simp [-aKeyEq, aMapRemoveList, hk, ih h]
theorem aMapRemoveList_len_sym_has (s : String) (kvs : List (AVal × AVal))
    (hnd : aMapNoDupList kvs = true) (hhas : aMapHasList (AVal.sym s) kvs = true) :
    (aMapRemoveList (AVal.sym s) kvs).length + 1 = kvs.length := by
  induction kvs with
  | nil => simp [aMapHasList] at hhas
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aMapNoDupList, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [aMapHasList] at hhas
    cases hk : aKeyEq (AVal.sym s) k1 with
    | true =>
      have hk1 : k1 = AVal.sym s := (aKeyEq_sym_iff s k1).mp hk
      subst hk1
      simp only [aMapRemoveList, hk, ↓reduceIte, List.length_cons]
      rw [aMapRemoveList_len_not_has (AVal.sym s) tl hnd.1]
    | false =>
      simp [-aKeyEq, hk] at hhas
      simp only [aMapRemoveList, hk, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hnd.2 hhas; omega
theorem aIsMap_put_sym (m : AVal) (s : String) (v : AVal) (hm : aIsMap m = true) :
    aIsMap (aMapPut m (AVal.sym s) v) = true := by
  cases m <;> simp [aIsMap, aMapPut, aHasNaN] at hm ⊢
theorem aIsMap_del_sym (m : AVal) (s : String) (hm : aIsMap m = true) :
    aIsMap (aMapDel m (AVal.sym s)) = true := by
  cases m <;> simp [aIsMap, aMapDel, aHasNaN] at hm ⊢
theorem aMapNoDup_put_sym (m : AVal) (s : String) (v : AVal)
    (hm : aIsMap m = true) (hnd : aMapNoDup m = true) :
    aMapNoDup (aMapPut m (AVal.sym s) v) = true := by
  cases m with
  | map kvs =>
    simp only [aMapNoDup] at hnd
    simp only [aMapPut, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte, aMapNoDup, aMapNoDupList]
    simp [aMapHasList_remove_sym_self, aMapNoDupList_remove _ _ hnd]
  | _ => simp [aIsMap] at hm
theorem aMapNoDup_del_sym (m : AVal) (s : String)
    (hm : aIsMap m = true) (hnd : aMapNoDup m = true) :
    aMapNoDup (aMapDel m (AVal.sym s)) = true := by
  cases m with
  | map kvs =>
    simp only [aMapNoDup] at hnd
    simp only [aMapDel, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte, aMapNoDup]
    exact aMapNoDupList_remove _ _ hnd
  | _ => simp [aIsMap] at hm
theorem aMapHasB_put_sym_same (m : AVal) (s : String) (v : AVal) (hm : aIsMap m = true) :
    aMapHasB (aMapPut m (AVal.sym s) v) (AVal.sym s) = true := by
  cases m with
  | map kvs => simp [aMapPut, aHasNaN, aMapHasB, aMapHasList, aKeyEq]
  | _ => simp [aIsMap] at hm
theorem aMapHasB_put_sym_ne (m : AVal) (s1 s2 : String) (v : AVal)
    (hm : aIsMap m = true) (hne : s1 ≠ s2) :
    aMapHasB (aMapPut m (AVal.sym s1) v) (AVal.sym s2) = aMapHasB m (AVal.sym s2) := by
  cases m with
  | map kvs =>
    have hd := aKeyEq_sym_disjoint s1 s2 hne
    simp [-aKeyEq, aMapPut, aHasNaN, aMapHasB, aMapHasList, hd.1, aMapHasList_remove_ne _ _ _ hd]
  | _ => simp [aIsMap] at hm
theorem aMapGet_put_sym_same (m : AVal) (s : String) (v : AVal) (hm : aIsMap m = true) :
    aMapGet (aMapPut m (AVal.sym s) v) (AVal.sym s) = v := by
  cases m with
  | map kvs => simp [aMapPut, aMapGet, aHasNaN, aMapGetList, aKeyEq]
  | _ => simp [aIsMap] at hm
theorem aMapGet_put_sym_ne (m : AVal) (s1 s2 : String) (v : AVal)
    (hm : aIsMap m = true) (hne : s1 ≠ s2) :
    aMapGet (aMapPut m (AVal.sym s1) v) (AVal.sym s2) = aMapGet m (AVal.sym s2) := by
  cases m with
  | map kvs =>
    have hd := aKeyEq_sym_disjoint s1 s2 hne
    simp [-aKeyEq, aMapPut, aMapGet, aHasNaN, aMapGetList, hd.1, aMapGetList_remove_ne _ _ _ hd]
  | _ => simp [aIsMap] at hm
theorem aMapHasB_del_sym_same (m : AVal) (s : String) (hm : aIsMap m = true) :
    aMapHasB (aMapDel m (AVal.sym s)) (AVal.sym s) = false := by
  cases m with
  | map kvs => simp [aMapDel, aHasNaN, aMapHasB, aMapHasList_remove_sym_self]
  | _ => simp [aIsMap] at hm
theorem aMapHasB_del_sym_ne (m : AVal) (s1 s2 : String)
    (hm : aIsMap m = true) (hne : s1 ≠ s2) :
    aMapHasB (aMapDel m (AVal.sym s1)) (AVal.sym s2) = aMapHasB m (AVal.sym s2) := by
  cases m with
  | map kvs =>
    have hd := aKeyEq_sym_disjoint s1 s2 hne
    simp [aMapDel, aHasNaN, aMapHasB, aMapHasList_remove_ne _ _ _ hd]
  | _ => simp [aIsMap] at hm
theorem aMapGet_del_sym_ne (m : AVal) (s1 s2 : String)
    (hm : aIsMap m = true) (hne : s1 ≠ s2) :
    aMapGet (aMapDel m (AVal.sym s1)) (AVal.sym s2) = aMapGet m (AVal.sym s2) := by
  cases m with
  | map kvs =>
    have hd := aKeyEq_sym_disjoint s1 s2 hne
    simp [aMapDel, aMapGet, aHasNaN, aMapGetList_remove_ne _ _ _ hd]
  | _ => simp [aIsMap] at hm
theorem aMapLenN_put_sym (m : AVal) (s : String) (v : AVal)
    (hm : aIsMap m = true) (hnd : aMapNoDup m = true) :
    aMapLenN (aMapPut m (AVal.sym s) v) = if aMapHasB m (AVal.sym s) then aMapLenN m else aMapLenN m + 1 := by
  cases m with
  | map kvs =>
    simp only [aMapNoDup] at hnd
    simp only [aMapPut, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte, aMapLenN, aMapHasB, List.length_cons]
    by_cases hh : aMapHasList (AVal.sym s) kvs = true
    case pos => have := aMapRemoveList_len_sym_has s kvs hnd hh; simp [hh, this]
    case neg => have hf : aMapHasList (AVal.sym s) kvs = false := Bool.eq_false_iff.mpr hh; have := aMapRemoveList_len_not_has (AVal.sym s) kvs hf; simp [hf, this]
  | _ => simp [aIsMap] at hm
theorem aMapLenN_del_sym (m : AVal) (s : String)
    (hm : aIsMap m = true) (hnd : aMapNoDup m = true) :
    aMapLenN (aMapDel m (AVal.sym s)) = if aMapHasB m (AVal.sym s) then aMapLenN m - 1 else aMapLenN m := by
  cases m with
  | map kvs =>
    simp only [aMapNoDup] at hnd
    simp only [aMapDel, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte, aMapLenN, aMapHasB]
    by_cases hh : aMapHasList (AVal.sym s) kvs = true
    case pos => have := aMapRemoveList_len_sym_has s kvs hnd hh; simp [hh]; omega
    case neg => have hf : aMapHasList (AVal.sym s) kvs = false := Bool.eq_false_iff.mpr hh; have := aMapRemoveList_len_not_has (AVal.sym s) kvs hf; simp [hf, this]
  | _ => simp [aIsMap] at hm
theorem aAllMapPairs_remove (P : AVal -> Bool) (k : AVal) (kvs : List (AVal × AVal))
    (h : aAllMapPairs P kvs = true) : aAllMapPairs P (aMapRemoveList k kvs) = true := by
  induction kvs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aAllMapPairs, Bool.and_eq_true] at h
    simp only [aMapRemoveList]
    split
    case isTrue => exact ih h.2
    case isFalse => simp [aAllMapPairs, h.1, ih h.2]
theorem aAllMapPairs_getList (P : AVal -> Bool) (k : AVal) (kvs : List (AVal × AVal))
    (h : aAllMapPairs P kvs = true) (hh : aMapHasList k kvs = true) : P (aMapGetList k kvs) = true := by
  induction kvs with
  | nil => simp [aMapHasList] at hh
  | cons hd tl ih =>
    obtain ⟨k1, v1⟩ := hd
    simp only [aAllMapPairs, Bool.and_eq_true] at h
    simp only [aMapHasList] at hh
    simp only [aMapGetList]
    cases hk : aKeyEq k k1 with
    | true => simp [-aKeyEq, h.1]
    | false => simp [-aKeyEq, hk] at hh ⊢; exact ih h.2 hh
theorem aAllMapPairs_getOrList (P : AVal -> Bool) (k d : AVal) (kvs : List (AVal × AVal))
    (h : aAllMapPairs P kvs = true) (hd : P d = true) : P (aMapGetOrList k d kvs) = true := by
  induction kvs with
  | nil => exact hd
  | cons p tl ih =>
    obtain ⟨k1, v1⟩ := p
    simp only [aAllMapPairs, Bool.and_eq_true] at h
    simp only [aMapGetOrList]
    split
    case isTrue => exact h.1
    case isFalse => exact ih h.2
theorem aMapGetOrList_of_has (k d : AVal) (kvs : List (AVal × AVal))
    (hh : aMapHasList k kvs = true) : aMapGetOrList k d kvs = aMapGetList k kvs := by
  induction kvs with
  | nil => simp [aMapHasList] at hh
  | cons p tl ih =>
    obtain ⟨k1, v1⟩ := p
    simp only [aMapHasList] at hh
    simp only [aMapGetOrList, aMapGetList]
    cases hk : aKeyEq k k1 with
    | true => simp [-aKeyEq]
    | false => simp [-aKeyEq, hk] at hh ⊢; exact ih hh
theorem aMapGetOrList_of_not_has (k d : AVal) (kvs : List (AVal × AVal))
    (hh : aMapHasList k kvs = false) : aMapGetOrList k d kvs = d := by
  induction kvs with
  | nil => rfl
  | cons p tl ih =>
    obtain ⟨k1, v1⟩ := p
    simp only [aMapHasList] at hh
    cases hk : aKeyEq k k1 with
    | true => simp [-aKeyEq, hk] at hh
    | false => simp [-aKeyEq, hk] at hh; simp [-aKeyEq, aMapGetOrList, hk, ih hh]
theorem aMapGetOr_sym_of_has (m : AVal) (s : String) (d : AVal)
    (hm : aIsMap m = true) (hh : aMapHasB m (AVal.sym s) = true) (hnd : aIsErr d = false) :
    aMapGetOr m (AVal.sym s) d = aMapGet m (AVal.sym s) := by
  cases m with
  | map kvs =>
    cases d <;> simp [aIsErr] at hnd
    all_goals simp [aMapGetOr, aMapGet, aHasNaN, aMapHasB] at hh ⊢; exact aMapGetOrList_of_has _ _ _ hh
  | _ => simp [aIsMap] at hm
theorem aMapGetOr_sym_of_not_has (m : AVal) (s : String) (d : AVal)
    (hm : aIsMap m = true) (hh : aMapHasB m (AVal.sym s) = false) (hnd : aIsErr d = false) :
    aMapGetOr m (AVal.sym s) d = d := by
  cases m with
  | map kvs =>
    cases d <;> simp [aIsErr] at hnd
    all_goals simp [aMapGetOr, aHasNaN, aMapHasB] at hh ⊢; exact aMapGetOrList_of_not_has _ _ _ hh
  | _ => simp [aIsMap] at hm
theorem aAllMapVals_get_str (P : AVal -> Bool) (m : AVal) (k : List UInt8)
    (hm : aAllMapVals P m = true) (hh : aMapHasB m (AVal.str k) = true) :
    P (aMapGet m (AVal.str k)) = true := by
  cases m with
  | map kvs =>
    simp only [aAllMapVals] at hm; simp only [aMapHasB] at hh
    simp only [aMapGet, aHasNaN, aMapAnyDataTagCmp_str, Bool.false_eq_true, ↓reduceIte]
    exact aAllMapPairs_getList P (AVal.str k) kvs hm hh
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_get_sym (P : AVal -> Bool) (m : AVal) (k : String)
    (hm : aAllMapVals P m = true) (hh : aMapHasB m (AVal.sym k) = true) :
    P (aMapGet m (AVal.sym k)) = true := by
  cases m with
  | map kvs =>
    simp only [aAllMapVals] at hm; simp only [aMapHasB] at hh
    simp only [aMapGet, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte]
    exact aAllMapPairs_getList P (AVal.sym k) kvs hm hh
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_getOr_str (P : AVal -> Bool) (m d : AVal) (k : List UInt8)
    (hm : aAllMapVals P m = true) (hd : P d = true) (hnd : aIsErr d = false) :
    P (aMapGetOr m (AVal.str k) d) = true := by
  cases m with
  | map kvs =>
    cases d <;> simp [aIsErr] at hnd
    all_goals simp only [aAllMapVals] at hm; simp only [aMapGetOr, aHasNaN, aMapAnyDataTagCmp_str, Bool.false_eq_true, ↓reduceIte]; exact aAllMapPairs_getOrList P _ _ kvs hm hd
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_getOr_sym (P : AVal -> Bool) (m d : AVal) (k : String)
    (hm : aAllMapVals P m = true) (hd : P d = true) (hnd : aIsErr d = false) :
    P (aMapGetOr m (AVal.sym k) d) = true := by
  cases m with
  | map kvs =>
    cases d <;> simp [aIsErr] at hnd
    all_goals simp only [aAllMapVals] at hm; simp only [aMapGetOr, aHasNaN, aMapAnyDataTagCmp_sym, Bool.false_eq_true, ↓reduceIte]; exact aAllMapPairs_getOrList P _ _ kvs hm hd
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_put_str (P : AVal -> Bool) (m v : AVal) (k : List UInt8)
    (hm : aAllMapVals P m = true) (hv : P v = true) :
    aAllMapVals P (aMapPut m (AVal.str k) v) = true := by
  cases m with
  | map kvs => simp only [aAllMapVals] at hm; simp [aMapPut, aHasNaN, aAllMapVals, aAllMapPairs, hv, aAllMapPairs_remove P _ kvs hm]
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_put_sym (P : AVal -> Bool) (m v : AVal) (k : String)
    (hm : aAllMapVals P m = true) (hv : P v = true) :
    aAllMapVals P (aMapPut m (AVal.sym k) v) = true := by
  cases m with
  | map kvs => simp only [aAllMapVals] at hm; simp [aMapPut, aHasNaN, aAllMapVals, aAllMapPairs, hv, aAllMapPairs_remove P _ kvs hm]
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_del_str (P : AVal -> Bool) (m : AVal) (k : List UInt8)
    (hm : aAllMapVals P m = true) : aAllMapVals P (aMapDel m (AVal.str k)) = true := by
  cases m with
  | map kvs => simp only [aAllMapVals] at hm; simp [aMapDel, aHasNaN, aAllMapVals, aAllMapPairs_remove P _ kvs hm]
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_del_sym (P : AVal -> Bool) (m : AVal) (k : String)
    (hm : aAllMapVals P m = true) : aAllMapVals P (aMapDel m (AVal.sym k)) = true := by
  cases m with
  | map kvs => simp only [aAllMapVals] at hm; simp [aMapDel, aHasNaN, aAllMapVals, aAllMapPairs_remove P _ kvs hm]
  | _ => simp [aAllMapVals] at hm
theorem aAllMapVals_get_isSym (P : AVal -> Bool) (m k : AVal)
    (hm : aAllMapVals P m = true) (hk : aIsSym k = true) (hh : aMapHasB m k = true) :
    P (aMapGet m k) = true := by
  cases k with | sym s => exact aAllMapVals_get_sym P m s hm hh | _ => simp [aIsSym] at hk
theorem aAllMapVals_getOr_isSym (P : AVal -> Bool) (m d k : AVal)
    (hm : aAllMapVals P m = true) (hk : aIsSym k = true) (hd : P d = true) (hnd : aIsErr d = false) :
    P (aMapGetOr m k d) = true := by
  cases k with | sym s => exact aAllMapVals_getOr_sym P m d s hm hd hnd | _ => simp [aIsSym] at hk
theorem aAllMapVals_put_isSym (P : AVal -> Bool) (m v k : AVal)
    (hm : aAllMapVals P m = true) (hk : aIsSym k = true) (hv : P v = true) :
    aAllMapVals P (aMapPut m k v) = true := by
  cases k with | sym s => exact aAllMapVals_put_sym P m v s hm hv | _ => simp [aIsSym] at hk
theorem aAllMapVals_del_isSym (P : AVal -> Bool) (m k : AVal)
    (hm : aAllMapVals P m = true) (hk : aIsSym k = true) :
    aAllMapVals P (aMapDel m k) = true := by
  cases k with | sym s => exact aAllMapVals_del_sym P m s hm | _ => simp [aIsSym] at hk
def aVecSetChecked (P : AVal -> Bool) (v i x : AVal)
    (_hx : P x = true := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_nth, aAllList_headOr, aAllVec_ref, aAllVec_getOr, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr]) | (simp_all; omega)) : AVal :=
  aVecSet v i x
@[simp] theorem aVecSetChecked_eq (P : AVal -> Bool) (v i x : AVal) (hx : P x = true) :
    aVecSetChecked P v i x hx = aVecSet v i x := rfl
def aMapPutChecked (P : AVal -> Bool) (m k x : AVal)
    (_hx : P x = true := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_nth, aAllList_headOr, aAllVec_ref, aAllVec_getOr, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr]) | (simp_all; omega)) : AVal :=
  aMapPut m k x
@[simp] theorem aMapPutChecked_eq (P : AVal -> Bool) (m k x : AVal) (hx : P x = true) :
    aMapPutChecked P m k x hx = aMapPut m k x := rfl
theorem aAllList_mono (P Q : AVal -> Bool) (h : ∀ x, P x = true → Q x = true) : ∀ (xs : AVal),
    aAllList P xs = true → aAllList Q xs = true
  | AVal.nil, _ => rfl
  | AVal.pair hd tl, hx => by simp only [aAllList, Bool.and_eq_true] at hx ⊢; exact ⟨h hd hx.1, aAllList_mono P Q h tl hx.2⟩
  | AVal.int _, hx => by simp [aAllList] at hx
  | AVal.float _, hx => by simp [aAllList] at hx
  | AVal.str _, hx => by simp [aAllList] at hx
  | AVal.sym _, hx => by simp [aAllList] at hx
  | AVal.vec _, hx => by simp [aAllList] at hx
  | AVal.rawStruct _ _ _, hx => by simp [aAllList] at hx
  | AVal.i64vec _, hx => by simp [aAllList] at hx
  | AVal.f64vec _, hx => by simp [aAllList] at hx
  | AVal.f32vec _, hx => by simp [aAllList] at hx
  | AVal.i32vec _, hx => by simp [aAllList] at hx
  | AVal.u8vec _, hx => by simp [aAllList] at hx
  | AVal.map _, hx => by simp [aAllList] at hx
  | AVal.err _, hx => by simp [aAllList] at hx
  | AVal.strbuf _, hx => by simp [aAllList] at hx
  | AVal.slice _ _ _, hx => by simp [aAllList] at hx
theorem aAllElems_mono (P Q : AVal -> Bool) (h : ∀ x, P x = true → Q x = true) (xs : List AVal)
    (hx : aAllElems P xs = true) : aAllElems Q xs = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp only [aAllElems, Bool.and_eq_true] at hx ⊢; exact ⟨h hd hx.1, ih hx.2⟩
theorem aAllVec_mono (P Q : AVal -> Bool) (h : ∀ x, P x = true → Q x = true) (v : AVal)
    (hv : aAllVec P v = true) : aAllVec Q v = true := by
  cases v with | vec xs => exact aAllElems_mono P Q h xs hv | _ => simp [aAllVec] at hv
theorem aAllMapPairs_mono (P Q : AVal -> Bool) (h : ∀ x, P x = true → Q x = true) (kvs : List (AVal × AVal))
    (hm : aAllMapPairs P kvs = true) : aAllMapPairs Q kvs = true := by
  induction kvs with
  | nil => rfl
  | cons p tl ih => obtain ⟨k, v⟩ := p; simp only [aAllMapPairs, Bool.and_eq_true] at hm ⊢; exact ⟨h v hm.1, ih hm.2⟩
theorem aAllMapVals_mono (P Q : AVal -> Bool) (h : ∀ x, P x = true → Q x = true) (m : AVal)
    (hm : aAllMapVals P m = true) : aAllMapVals Q m = true := by
  cases m with | map kvs => exact aAllMapPairs_mono P Q h kvs hm | _ => simp [aAllMapVals] at hm
@[simp] def aVecAppend : AVal -> AVal -> AVal
  | AVal.vec xs, AVal.vec ys => if xs.length + ys.length ≤ 33554432 then AVal.vec (xs ++ ys) else AVal.err "oob"
  | AVal.i64vec xs, AVal.i64vec ys => if xs.length + ys.length ≤ 33554432 then AVal.i64vec (xs ++ ys) else AVal.err "oob"
  | AVal.i32vec xs, AVal.i32vec ys => if xs.length + ys.length ≤ 134217724 then AVal.i32vec (xs ++ ys) else AVal.err "oob"
  | AVal.u8vec xs, AVal.u8vec ys => if xs.length + ys.length ≤ 268435456 then AVal.u8vec (xs ++ ys) else AVal.err "oob"
  | AVal.f32vec xs, AVal.f32vec ys => if xs.length + ys.length ≤ 134217724 then AVal.f32vec (xs ++ ys) else AVal.err "oob"
  | AVal.f64vec xs, AVal.f64vec ys => if xs.length + ys.length ≤ 33554432 then AVal.f64vec (xs ++ ys) else AVal.err "oob"
  | _, _ => AVal.err "type"
@[simp] def aVecPush : AVal -> AVal -> AVal
  | AVal.vec xs, x => if xs.length + 1 ≤ 33554432 then AVal.vec (xs ++ [x]) else AVal.err "oob"
  | AVal.i64vec xs, AVal.int n =>
    if -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 then
      if xs.length + 1 ≤ 33554432 then AVal.i64vec (xs ++ [n]) else AVal.err "oob"
    else AVal.err "type"
  | AVal.i32vec xs, AVal.int n =>
    if -2147483648 ≤ n ∧ n ≤ 2147483647 then
      if xs.length + 1 ≤ 134217724 then AVal.i32vec (xs ++ [n]) else AVal.err "oob"
    else AVal.err "i32-range"
  | AVal.u8vec xs, AVal.int n =>
    if 0 ≤ n ∧ n ≤ 255 then
      if xs.length + 1 ≤ 268435456 then AVal.u8vec (xs ++ [n]) else AVal.err "oob"
    else AVal.err "u8-range"
  | AVal.f32vec xs, x =>
    if aIsNum x then
      if xs.length + 1 ≤ 134217724 then AVal.f32vec (xs ++ [aValToF32Bits x]) else AVal.err "oob"
    else AVal.err "type"
  | AVal.f64vec xs, x =>
    if aIsNum x then
      if xs.length + 1 ≤ 33554432 then AVal.f64vec (xs ++ [aValToF64Bits x]) else AVal.err "oob"
    else AVal.err "type"
  | _, _ => AVal.err "type"
@[simp] def aVecSub : AVal -> AVal -> AVal -> AVal
  | AVal.vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | AVal.i64vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.i64vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | AVal.i32vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.i32vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | AVal.u8vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.u8vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | AVal.f32vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.f32vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | AVal.f64vec xs, AVal.int lo, AVal.int hi =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length then AVal.f64vec ((xs.drop lo.toNat).take (hi - lo).toNat) else AVal.err "oob"
  | _, _, _ => AVal.err "type"
@[simp] def aVecTake (v k : AVal) : AVal := aVecSub v (AVal.int 0) k
@[simp] def aVecDrop (v k : AVal) : AVal := aVecSub v k (aLen v)
@[simp] def aVecTail (v : AVal) : AVal := aVecSub v (AVal.int 1) (aLen v)
theorem aVecAppend_vec_len (xs ys : List AVal) (h : xs.length + ys.length ≤ 33554432) :
    aLen (aVecAppend (AVal.vec xs) (AVal.vec ys)) = AVal.int (Int.ofNat xs.length + Int.ofNat ys.length) := by
  simp [aVecAppend, h, aLen]
theorem aVecAppend_i64_len (xs ys : List Int) (h : xs.length + ys.length ≤ 33554432) :
    aLen (aVecAppend (AVal.i64vec xs) (AVal.i64vec ys)) = AVal.int (Int.ofNat xs.length + Int.ofNat ys.length) := by
  simp [aVecAppend, h, aLen]
theorem aVecAppend_i32_len (xs ys : List Int) (h : xs.length + ys.length ≤ 134217724) :
    aLen (aVecAppend (AVal.i32vec xs) (AVal.i32vec ys)) = AVal.int (Int.ofNat xs.length + Int.ofNat ys.length) := by
  simp [aVecAppend, h, aLen]
theorem aVecAppend_u8_len (xs ys : List Int) (h : xs.length + ys.length ≤ 268435456) :
    aLen (aVecAppend (AVal.u8vec xs) (AVal.u8vec ys)) = AVal.int (Int.ofNat xs.length + Int.ofNat ys.length) := by
  simp [aVecAppend, h, aLen]
theorem aVecPush_vec_len (xs : List AVal) (x : AVal) (h : xs.length + 1 ≤ 33554432) :
    aLen (aVecPush (AVal.vec xs) x) = AVal.int (Int.ofNat xs.length + 1) := by
  simp [aVecPush, h, aLen]
theorem aVecPush_i64_len (xs : List Int) (n : Int)
    (hr : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) (h : xs.length + 1 ≤ 33554432) :
    aLen (aVecPush (AVal.i64vec xs) (AVal.int n)) = AVal.int (Int.ofNat xs.length + 1) := by
  simp [aVecPush, hr, h, aLen]
theorem aVecPush_i32_len (xs : List Int) (n : Int)
    (hr : -2147483648 ≤ n ∧ n ≤ 2147483647) (h : xs.length + 1 ≤ 134217724) :
    aLen (aVecPush (AVal.i32vec xs) (AVal.int n)) = AVal.int (Int.ofNat xs.length + 1) := by
  simp [aVecPush, hr, h, aLen]
theorem aVecPush_u8_len (xs : List Int) (n : Int)
    (hr : 0 ≤ n ∧ n ≤ 255) (h : xs.length + 1 ≤ 268435456) :
    aLen (aVecPush (AVal.u8vec xs) (AVal.int n)) = AVal.int (Int.ofNat xs.length + 1) := by
  simp [aVecPush, hr, h, aLen]
theorem aVecSub_vec_len (xs : List AVal) (lo hi : Int)
    (h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length) :
    aLen (aVecSub (AVal.vec xs) (AVal.int lo) (AVal.int hi)) = AVal.int (hi - lo) := by
  simp only [Int.ofNat_eq_natCast] at h; simp [aVecSub, h, aLen]; omega
theorem aVecSub_i64_len (xs : List Int) (lo hi : Int)
    (h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length) :
    aLen (aVecSub (AVal.i64vec xs) (AVal.int lo) (AVal.int hi)) = AVal.int (hi - lo) := by
  simp only [Int.ofNat_eq_natCast] at h; simp [aVecSub, h, aLen]; omega
def aVecAppendChecked {α : Type} (cap : Int) (xs ys : List α)
    (_h_size : Int.ofNat xs.length + Int.ofNat ys.length ≤ cap := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  xs ++ ys
@[simp] theorem aVecAppendChecked_length {α : Type} (cap : Int) (xs ys : List α)
    (h : Int.ofNat xs.length + Int.ofNat ys.length ≤ cap) :
    (aVecAppendChecked cap xs ys h).length = xs.length + ys.length := by
  simp [aVecAppendChecked]
def aVecPushChecked {α : Type} (cap : Int) (xs : List α) (x : α)
    (_h_size : Int.ofNat xs.length + 1 ≤ cap := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  xs ++ [x]
@[simp] theorem aVecPushChecked_length {α : Type} (cap : Int) (xs : List α) (x : α)
    (h : Int.ofNat xs.length + 1 ≤ cap) :
    (aVecPushChecked cap xs x h).length = xs.length + 1 := by
  simp [aVecPushChecked]
def aVecPushIntChecked (cap lo hi : Int) (xs : List Int) (x : Int)
    (_h_size : Int.ofNat xs.length + 1 ≤ cap := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega))
    (_h_elem : lo ≤ x ∧ x ≤ hi := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List Int :=
  xs ++ [x]
@[simp] theorem aVecPushIntChecked_length (cap lo hi : Int) (xs : List Int) (x : Int)
    (hs : Int.ofNat xs.length + 1 ≤ cap) (he : lo ≤ x ∧ x ≤ hi) :
    (aVecPushIntChecked cap lo hi xs x hs he).length = xs.length + 1 := by
  simp [aVecPushIntChecked]
def aVecSubChecked {α : Type} (xs : List α) (lo hi : Int)
    (_h_bounds : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  (xs.drop lo.toNat).take (hi - lo).toNat
@[simp] theorem aVecSubChecked_length {α : Type} (xs : List α) (lo hi : Int)
    (h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Int.ofNat xs.length) :
    (aVecSubChecked xs lo hi h).length = (hi - lo).toNat := by
  simp only [aVecSubChecked, List.length_take, List.length_drop]; simp only [Int.ofNat_eq_natCast] at *; omega
def aVecTakeChecked {α : Type} (xs : List α) (k : Int)
    (_h_bounds : 0 ≤ k ∧ k ≤ Int.ofNat xs.length := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  xs.take k.toNat
@[simp] theorem aVecTakeChecked_length {α : Type} (xs : List α) (k : Int)
    (h : 0 ≤ k ∧ k ≤ Int.ofNat xs.length) :
    (aVecTakeChecked xs k h).length = k.toNat := by
  simp only [aVecTakeChecked, List.length_take]; simp only [Int.ofNat_eq_natCast] at *; omega
def aVecDropChecked {α : Type} (xs : List α) (k : Int)
    (_h_bounds : 0 ≤ k ∧ k ≤ Int.ofNat xs.length := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  xs.drop k.toNat
@[simp] theorem aVecDropChecked_length {α : Type} (xs : List α) (k : Int)
    (h : 0 ≤ k ∧ k ≤ Int.ofNat xs.length) :
    (aVecDropChecked xs k h).length = xs.length - k.toNat := by
  simp only [aVecDropChecked, List.length_drop]
def aVecTailChecked {α : Type} (xs : List α)
    (_h_nonempty : 1 ≤ Int.ofNat xs.length := by first | omega | ((try simp [Int.ofNat_eq_natCast]); (try simp_all [Int.ofNat_eq_natCast]); all_goals omega)) : List α :=
  xs.drop 1
@[simp] theorem aVecTailChecked_length {α : Type} (xs : List α)
    (h : 1 ≤ Int.ofNat xs.length) :
    (aVecTailChecked xs h).length = xs.length - 1 := by
  simp only [aVecTailChecked, List.length_drop]
inductive OptionVal (a : Type) where
  | none : OptionVal a
  | some (val : a) : OptionVal a
  deriving Repr, DecidableEq

inductive Result (ok : Type) (err : Type) where
  | ok (val : ok) : Result ok err
  | err (msg : err) : Result ok err
  deriving Repr, DecidableEq

/-- Alien type: (opt : OptionVal Int) -> (fallback : Int) -> Int -/
def unwrap_positive (__xal_var_opt : AVal) (__xal_var_fallback : AVal) : AVal :=
  (aGuardTy ((fun __xal_v => aIsDataTag "__data_6:option:none" __xal_v || aIsDataTag "__data_6:option:some" __xal_v) __xal_var_opt) __xal_var_opt (aGuard (aIn61 __xal_var_fallback) (aRet61 (let __xal_m := __xal_var_opt; if aIsErr __xal_m then __xal_m else (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 1)))) (aPatDataTag __xal_m "__data_6:option:none")) (aUnmodelled "match:143-18-734-3531269776-1388406958-354960880-2369126176" __xal_m)) then __xal_var_fallback else (let __xal_fall := fun (_ : Unit) => (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:option:some")) (aUnmodelled "match:143-18-8-1398911107-349156597-1193873461-2862006747" __xal_m)) then __xal_var_fallback else AVal.nil); (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:option:some")) (aUnmodelled "match:143-131-286-1567354126-3006735972-1280155054-3709499438" __xal_m)) then (let __xal_var_v := (aVecRef __xal_m (AVal.int 1)); (if aTruth (aGt __xal_var_v (AVal.int 0)) then __xal_var_v else __xal_fall ())) else __xal_fall ())))))))

@[simp] def unwrap_positive_typed (__xal_var_opt : OptionVal Int) (__xal_var_fallback : Int) (_h_req0 : __xal_var_fallback ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (let __xal_fall : Unit → Int := fun (_ : Unit) => (match __xal_var_opt with | .none => __xal_var_fallback | .some _ => __xal_var_fallback); (match __xal_var_opt with | .none => __xal_var_fallback | .some __xal_var_v => (if _h_wg : __xal_var_v > 0 then __xal_var_v else __xal_fall ())))

set_option linter.unusedSimpArgs false in
theorem unwrap_positive_spec (__xal_var_opt : OptionVal Int) (__xal_var_fallback : Int) (_h_req0 : __xal_var_fallback ≥ 0) :
    let __xal_result := unwrap_positive_typed __xal_var_opt __xal_var_fallback _h_req0
    __xal_result ≥ 0 := by
  (try unfold unwrap_positive_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms unwrap_positive_spec

/-- Alien type: (res : Result Int (List UInt8)) -> Int -/
def score_result (__xal_var_res : AVal) : AVal :=
  (aGuardTy ((fun __xal_v => aIsDataTag "__data_6:result:ok" __xal_v || aIsDataTag "__data_6:result:err" __xal_v) __xal_var_res) __xal_var_res (aRet61 (let __xal_m := __xal_var_res; if aIsErr __xal_m then __xal_m else (let __xal_fall := fun (_ : Unit) => (let __xal_fall := fun (_ : Unit) => (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:result:ok")) (aUnmodelled "match:141-12-339-2265414644-2849751270-2003558200-413390724" __xal_m)) then (AVal.int 0) else (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:result:err")) (aUnmodelled "match:142-71-8-1701100084-1813935714-1217717596-3299329860" __xal_m)) then (let __xal_var__95_msg := (aVecRef __xal_m (AVal.int 1)); (AVal.int 0)) else AVal.nil)); (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:result:ok")) (aUnmodelled "match:141-131-611-4247897275-2920730757-3322085817-2181956163" __xal_m)) then (let __xal_var_n := (aVecRef __xal_m (AVal.int 1)); (if aTruth (aGt __xal_var_n (AVal.int 0)) then __xal_var_n else __xal_fall ())) else __xal_fall ())); (if aTruth (aPatTake (aPatAnd (aPatAnd (some (aTruth (aVecP __xal_m))) (some (decide (aVecLen __xal_m = AVal.int 2)))) (aPatDataTag __xal_m "__data_6:result:ok")) (aUnmodelled "match:141-220-1057-3108773930-2796149472-3301786474-3127298874" __xal_m)) then (let __xal_var_n := (aVecRef __xal_m (AVal.int 1)); (if aTruth (if aTruth (aGt __xal_var_n (AVal.int 10)) then (aLt __xal_var_n (AVal.int 1000000)) else AVal.nil) then (aMul __xal_var_n (AVal.int 2)) else __xal_fall ())) else __xal_fall ())))))

@[simp] def score_result_typed (__xal_var_res : Result Int (List UInt8)) : Int :=
  (let __xal_fall : Unit → Int := fun (_ : Unit) => (let __xal_fall : Unit → Int := fun (_ : Unit) => (match __xal_var_res with | .ok _ => 0 | .err __xal_var__95_msg => 0); (match __xal_var_res with | .ok __xal_var_n => (if _h_wg : __xal_var_n > 0 then __xal_var_n else __xal_fall ()) | _ => __xal_fall ())); (match __xal_var_res with | .ok __xal_var_n => (if _h_wg : ((decide (__xal_var_n > 10)) && (decide (__xal_var_n < 1000000))) then (__xal_var_n * 2) else __xal_fall ()) | _ => __xal_fall ()))

set_option linter.unusedSimpArgs false in
theorem score_result_spec (__xal_var_res : Result Int (List UInt8)) :
    let __xal_result := score_result_typed __xal_var_res
    __xal_result ≥ 0 := by
  (try unfold score_result_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms score_result_spec

/-- Alien type: (x : Int) -> (lo : Int) -> (hi : Int) -> Int -/
def clamp (__xal_var_x : AVal) (__xal_var_lo : AVal) (__xal_var_hi : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_x) (aGuard (aIn61 __xal_var_lo) (aGuard (aIn61 __xal_var_hi) (aRet61 (if aTruth (aLt __xal_var_x __xal_var_lo) then __xal_var_lo else (if aTruth (aGt __xal_var_x __xal_var_hi) then __xal_var_hi else __xal_var_x))))))

@[simp] def clamp_typed (__xal_var_x : Int) (__xal_var_lo : Int) (__xal_var_hi : Int) (_h_req0 : __xal_var_lo ≤ __xal_var_hi := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_x < __xal_var_lo then __xal_var_lo else (if _h : __xal_var_x > __xal_var_hi then __xal_var_hi else __xal_var_x))

set_option linter.unusedSimpArgs false in
theorem clamp_spec (__xal_var_x : Int) (__xal_var_lo : Int) (__xal_var_hi : Int) (_h_req0 : __xal_var_lo ≤ __xal_var_hi) :
    let __xal_result := clamp_typed __xal_var_x __xal_var_lo __xal_var_hi _h_req0
    (__xal_result ≥ __xal_var_lo ∧ __xal_result ≤ __xal_var_hi) := by
  (try unfold clamp_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms clamp_spec

/-- Alien type: (balance : Int) -> (spend : Int) -> Int -/
def debit_safe (__xal_var_balance : AVal) (__xal_var_spend : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_balance) (aGuard (aIn61 __xal_var_spend) (aRet61 (if aTruth (aGt __xal_var_spend __xal_var_balance) then (AVal.int 0) else (aSub __xal_var_balance __xal_var_spend)))))

def debit_safe_int (__xal_var_balance : Int) (__xal_var_spend : Int) : Int :=
  (if __xal_var_spend > __xal_var_balance then 0 else (__xal_var_balance - __xal_var_spend))

@[simp] def debit_safe_typed (__xal_var_balance : Int) (__xal_var_spend : Int) (_h_req0 : __xal_var_balance ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) (_h_req1 : __xal_var_spend ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_spend > __xal_var_balance then 0 else (__xal_var_balance - __xal_var_spend))

set_option linter.unusedSimpArgs false in
theorem debit_safe_spec (__xal_var_balance : Int) (__xal_var_spend : Int) (_h_req0 : __xal_var_balance ≥ 0) (_h_req1 : __xal_var_spend ≥ 0) :
    let __xal_result := debit_safe_typed __xal_var_balance __xal_var_spend _h_req0 _h_req1
    (__xal_result ≥ 0 ∧ __xal_result ≤ __xal_var_balance) := by
  (try unfold debit_safe_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms debit_safe_spec

/-- Alien type: (x : Int) -> Int -/
def abs_val (__xal_var_x : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_x) (aRet61 (if aTruth (aLt __xal_var_x (AVal.int 0)) then (aSub (AVal.int 0) __xal_var_x) else __xal_var_x)))

def abs_val_int (__xal_var_x : Int) : Int :=
  (if __xal_var_x < 0 then (0 - __xal_var_x) else __xal_var_x)

@[simp] def abs_val_typed (__xal_var_x : Int) (_h_req0 : __xal_var_x > (-1152921504606846976) := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_x < 0 then (0 - __xal_var_x) else __xal_var_x)

set_option linter.unusedSimpArgs false in
theorem abs_val_spec (__xal_var_x : Int) (_h_req0 : __xal_var_x > (-1152921504606846976)) :
    let __xal_result := abs_val_typed __xal_var_x _h_req0
    __xal_result ≥ 0 := by
  (try unfold abs_val_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms abs_val_spec

/-- Alien type: (a : Int) -> (b : Int) -> Int -/
def max2 (__xal_var_a : AVal) (__xal_var_b : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_a) (aGuard (aIn61 __xal_var_b) (aRet61 (if aTruth (aGe __xal_var_a __xal_var_b) then __xal_var_a else __xal_var_b))))

def max2_int (__xal_var_a : Int) (__xal_var_b : Int) : Int :=
  (if __xal_var_a >= __xal_var_b then __xal_var_a else __xal_var_b)

@[simp] def max2_typed (__xal_var_a : Int) (__xal_var_b : Int) : Int :=
  (if _h : __xal_var_a >= __xal_var_b then __xal_var_a else __xal_var_b)

set_option linter.unusedSimpArgs false in
theorem max2_spec (__xal_var_a : Int) (__xal_var_b : Int) :
    let __xal_result := max2_typed __xal_var_a __xal_var_b
    (__xal_result ≥ __xal_var_a ∧ __xal_result ≥ __xal_var_b) := by
  (try unfold max2_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms max2_spec

/-- Alien type: (n : Int) -> Int -/
def half_nonneg (__xal_var_n : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_n) (aRet61 (aDiv __xal_var_n (AVal.int 2))))

def half_nonneg_int (__xal_var_n : Int) : Int :=
  (Int.fdiv __xal_var_n 2)

@[simp] def half_nonneg_typed (__xal_var_n : Int) (_h_req0 : __xal_var_n ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (Int.fdiv __xal_var_n 2)

set_option linter.unusedSimpArgs false in
theorem half_nonneg_spec (__xal_var_n : Int) (_h_req0 : __xal_var_n ≥ 0) :
    let __xal_result := half_nonneg_typed __xal_var_n _h_req0
    __xal_result ≥ 0 := by
  (try unfold half_nonneg_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms half_nonneg_spec

/-- Alien type: (xs : List Int) -> Int -/
def list_empty_len (__xal_var_xs : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_xs) __xal_var_xs (aRet61 (aLen __xal_var_xs)))

@[simp] def list_empty_len_typed (__xal_var_xs : List Int) (_h_req0 : (__xal_var_xs).isEmpty = true := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (Int.ofNat (__xal_var_xs).length)

set_option linter.unusedSimpArgs false in
theorem list_empty_len_spec (__xal_var_xs : List Int) (_h_req0 : (__xal_var_xs).isEmpty = true) :
    let __xal_result := list_empty_len_typed __xal_var_xs _h_req0
    __xal_result = 0 := by
  (try unfold list_empty_len_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms list_empty_len_spec

/-- Alien type: (n : Int) -> Int -/
def make_len (__xal_var_n : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_n) (aRet61 (aI64VecLen (aI64VecMake __xal_var_n (AVal.int 0)))))

@[simp] def make_len_typed (__xal_var_n : Int) (_h_req0 : (__xal_var_n ≥ 0 ∧ __xal_var_n ≤ 33554432) := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (aI64VecLenTyped (aI64VecMakeTyped __xal_var_n 0))

set_option linter.unusedSimpArgs false in
theorem make_len_spec (__xal_var_n : Int) (_h_req0 : (__xal_var_n ≥ 0 ∧ __xal_var_n ≤ 33554432)) :
    let __xal_result := make_len_typed __xal_var_n _h_req0
    __xal_result = __xal_var_n := by
  (try unfold make_len_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms make_len_spec

/-- Alien type: (v : List Int) -> (i : Int) -> (x : Int) -> Int -/
def set_len (__xal_var_v : AVal) (__xal_var_i : AVal) (__xal_var_x : AVal) : AVal :=
  (aGuardTy (aIsI64Vec __xal_var_v) __xal_var_v (aGuard (aIn61 __xal_var_i) (aGuard (aIn61 __xal_var_x) (aRet61 (aI64VecLen (aI64VecSet __xal_var_v __xal_var_i __xal_var_x))))))

@[simp] def set_len_typed (__xal_var_v : List Int) (__xal_var_i : Int) (__xal_var_x : Int) (_h_req0 : (__xal_var_i ≥ 0 ∧ __xal_var_i < (aI64VecLenTyped __xal_var_v)) := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (aI64VecLenTyped (aI64VecSetTyped __xal_var_v __xal_var_i __xal_var_x))

set_option linter.unusedSimpArgs false in
theorem set_len_spec (__xal_var_v : List Int) (__xal_var_i : Int) (__xal_var_x : Int) (_h_req0 : (__xal_var_i ≥ 0 ∧ __xal_var_i < (aI64VecLenTyped __xal_var_v))) :
    let __xal_result := set_len_typed __xal_var_v __xal_var_i __xal_var_x _h_req0
    __xal_result = (aI64VecLenTyped __xal_var_v) := by
  (try unfold set_len_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms set_len_spec

/-- Alien type: (v : List Int) -> (x : Int) -> Int -/
def ref_set_same (__xal_var_v : AVal) (__xal_var_x : AVal) : AVal :=
  (aGuardTy (aIsI64Vec __xal_var_v) __xal_var_v (aGuard (aIn61 __xal_var_x) (aRet61 (aI64VecRef (aI64VecSet __xal_var_v (AVal.int 0) __xal_var_x) (AVal.int 0)))))

@[simp] def ref_set_same_typed (__xal_var_v : List Int) (__xal_var_x : Int) (_h_req0 : (aI64VecLenTyped __xal_var_v) > 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (aI64VecRefTyped (aI64VecSetTyped __xal_var_v 0 __xal_var_x) 0)

set_option linter.unusedSimpArgs false in
theorem ref_set_same_spec (__xal_var_v : List Int) (__xal_var_x : Int) (_h_req0 : (aI64VecLenTyped __xal_var_v) > 0) :
    let __xal_result := ref_set_same_typed __xal_var_v __xal_var_x _h_req0
    __xal_result = __xal_var_x := by
  (try unfold ref_set_same_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms ref_set_same_spec

/-- Alien type: (xs : List Int) -> Int -/
def list_nonneg (__xal_var_xs : AVal) : AVal :=
  (aGuardTy (aIsList __xal_var_xs) __xal_var_xs (aRet61 (aLen __xal_var_xs)))

@[simp] def list_nonneg_typed (__xal_var_xs : List Int) : Int :=
  (Int.ofNat (__xal_var_xs).length)

set_option linter.unusedSimpArgs false in
theorem list_nonneg_spec (__xal_var_xs : List Int) :
    let __xal_result := list_nonneg_typed __xal_var_xs
    __xal_result ≥ 0 := by
  (try unfold list_nonneg_typed at *); 
    first
    | rfl
    | omega
    | (simp only [aFxWrap, aFxModVal, aFxHalf] at *; omega)
    | (simp only [aFxWrap, aFxModVal, aFxHalf]; decide)
    | grind (splits := 32)
    | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]
    | (dsimp only; grind [aFxWrap_of_bounds, aFxWrap_aFxMulInt, aFxWrap_aFxAddInt, aFxWrap_aFxSubInt, aFxWrap_aFxDivInt, aFxAddInt, aFxSubInt, aFxMulInt_of_small])
    | ((repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
       all_goals (try omega); all_goals (try (simp_all; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]))
#print axioms list_nonneg_spec

/-- Alien type: (n : Int) -> Int -/
def countdown (fuel : Nat) (__xal_var_n : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuard (aIn61 __xal_var_n) (aRet61 (if aTruth (aLe __xal_var_n (AVal.int 0)) then (AVal.int 0) else (countdown fuel (aSub __xal_var_n (AVal.int 1))))))

def countdown_typed (__xal_var_n : Int) (_h_req0 : __xal_var_n ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_n <= 0 then 0 else (countdown_typed (__xal_var_n - 1)))
termination_by __xal_var_n.toNat
decreasing_by all_goals (try simp_wf); first | omega | simp_all | (simp_all; omega)

set_option linter.unusedSimpArgs false in
theorem countdown_spec (__xal_var_n : Int) (_h_req0 : __xal_var_n ≥ 0) :
    let __xal_result := countdown_typed __xal_var_n _h_req0
    (__xal_result = 0 ∧ __xal_var_n ≥ 0) := by
  fun_induction countdown_typed __xal_var_n _h_req0 <;> (try simp_all +zetaDelta) <;>
    (repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all +zetaDelta | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
    all_goals (try omega); all_goals (try (simp_all +zetaDelta; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc])
#print axioms countdown_spec

-- Axiom audits of the inlined prelude theorems
#print axioms aTruth_aBool
#print axioms aFxWrap_of_bounds
#print axioms aFxWrap_aFxAddInt
#print axioms aFxWrap_aFxSubInt
#print axioms aFxWrap_aFxMulInt
#print axioms aFxWrap_aFxDivInt
#print axioms aFxMulInt_of_small
#print axioms aMapAnyDataTagCmp_sym
#print axioms aMapAnyDataTagCmp_str
#print axioms aMapAnyDataTagCmp_nil
#print axioms aMapGetList_remove_ne
#print axioms aMapGetOrList_remove_ne
#print axioms aMapHasList_remove_ne
#print axioms aTruth_if_true_nil
#print axioms aI64VecLenTyped_set
#print axioms aI32VecLenTyped_set
#print axioms aU8VecLenTyped_set
#print axioms aF32VecLenTyped_set
#print axioms aF32VecLenTyped_scale
#print axioms aIntPred_unbox
#print axioms aFix61Pred_unbox
#print axioms aFix61Pred_in61
#print axioms aStrPred_unbox
#print axioms aSymPred_val
#print axioms aIntPred_noErr
#print axioms aFix61Pred_noErr
#print axioms aStrPred_noErr
#print axioms aSymPred_noErr
#print axioms aLenAcc_shift
#print axioms aAllList_car
#print axioms aAllList_cdr
#print axioms aAllList_cons
#print axioms aAllList_headOr
#print axioms aAllList_nthNat
#print axioms aAllList_nth
#print axioms aAllList_append
#print axioms aAllList_revAcc
#print axioms aAllList_reverse
#print axioms aAllElems_getElemOpt
#print axioms aAllElems_set
#print axioms aAllVec_ref
#print axioms aAllVec_getOr
#print axioms aAllVec_set
#print axioms aVecLen_set_vec
#print axioms aMapHasList_remove_imp
#print axioms aMapNoDupList_remove
#print axioms aKeyEq_sym_iff
#print axioms aKeyEq_sym_disjoint
#print axioms aMapHasList_remove_sym_self
#print axioms aMapRemoveList_len_not_has
#print axioms aMapRemoveList_len_sym_has
#print axioms aIsMap_put_sym
#print axioms aIsMap_del_sym
#print axioms aMapNoDup_put_sym
#print axioms aMapNoDup_del_sym
#print axioms aMapHasB_put_sym_same
#print axioms aMapHasB_put_sym_ne
#print axioms aMapGet_put_sym_same
#print axioms aMapGet_put_sym_ne
#print axioms aMapHasB_del_sym_same
#print axioms aMapHasB_del_sym_ne
#print axioms aMapGet_del_sym_ne
#print axioms aMapLenN_put_sym
#print axioms aMapLenN_del_sym
#print axioms aAllMapPairs_remove
#print axioms aAllMapPairs_getList
#print axioms aAllMapPairs_getOrList
#print axioms aMapGetOrList_of_has
#print axioms aMapGetOrList_of_not_has
#print axioms aMapGetOr_sym_of_has
#print axioms aMapGetOr_sym_of_not_has
#print axioms aAllMapVals_get_str
#print axioms aAllMapVals_get_sym
#print axioms aAllMapVals_getOr_str
#print axioms aAllMapVals_getOr_sym
#print axioms aAllMapVals_put_str
#print axioms aAllMapVals_put_sym
#print axioms aAllMapVals_del_str
#print axioms aAllMapVals_del_sym
#print axioms aAllMapVals_get_isSym
#print axioms aAllMapVals_getOr_isSym
#print axioms aAllMapVals_put_isSym
#print axioms aAllMapVals_del_isSym
#print axioms aVecSetChecked_eq
#print axioms aMapPutChecked_eq
#print axioms aAllList_mono
#print axioms aAllElems_mono
#print axioms aAllVec_mono
#print axioms aAllMapPairs_mono
#print axioms aAllMapVals_mono
#print axioms aVecAppend_vec_len
#print axioms aVecAppend_i64_len
#print axioms aVecAppend_i32_len
#print axioms aVecAppend_u8_len
#print axioms aVecPush_vec_len
#print axioms aVecPush_i64_len
#print axioms aVecPush_i32_len
#print axioms aVecPush_u8_len
#print axioms aVecSub_vec_len
#print axioms aVecSub_i64_len
#print axioms aVecAppendChecked_length
#print axioms aVecPushChecked_length
#print axioms aVecPushIntChecked_length
#print axioms aVecSubChecked_length
#print axioms aVecTakeChecked_length
#print axioms aVecDropChecked_length
#print axioms aVecTailChecked_length

end ContractsDemo
