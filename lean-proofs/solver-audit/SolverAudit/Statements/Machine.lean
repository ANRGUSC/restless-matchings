import SolverAudit.Statements.Addresses

namespace RestlessMatchings.NativeSolver.Binary
open OAI.Optimization.LinearProgramming.RAM (Instr)

variable {A : Type}

def readTable (zero : A) (table : List A) (j : ℕ) : A := (table.drop j).headD zero

def writeTable (zero : A) (capacity dst : ℕ) (value : A) (table : List A) : List A :=
  (List.range capacity).map (fun j => if j=dst then value else readTable zero table j)

def Frame := ℕ × ℕ × ℕ × List ℚ × List ℕ

namespace Frame
def cap (f : Frame) := f.1
def pc (f : Frame) := f.2.1
def tag (f : Frame) := f.2.2.1
def values (f : Frame) := f.2.2.2.1
def indices (f : Frame) := f.2.2.2.2
def data (f : Frame) := readTable (0 : ℚ) f.values
def index (f : Frame) := readTable (0 : ℕ) f.indices
end Frame

namespace Frame

def setPC (f : Frame) (pc : ℕ) : Frame := (f.cap,pc,f.tag,f.values,f.indices)
def halt (f : Frame) (tag : ℕ) : Frame := (f.cap,f.pc,tag+1,f.values,f.indices)
def putData (f : Frame) (dst : ℕ) (value : ℚ) : Frame :=
  (f.cap,f.pc+1,f.tag,writeTable 0 f.cap dst value f.values,f.indices)
def putIndex (f : Frame) (dst value : ℕ) : Frame :=
  (f.cap,f.pc+1,f.tag,f.values,writeTable 0 f.cap dst value f.indices)

def execute (i : Instr) (f : Frame) : Frame :=
  match i with
  | .const d q => f.putData d q
  | .copy d a => f.putData d (f.data a)
  | .add d a b => f.putData d (f.data a + f.data b)
  | .sub d a b => f.putData d (f.data a - f.data b)
  | .mul d a b => f.putData d (f.data a * f.data b)
  | .div d a b => f.putData d (f.data a / f.data b)
  | .load d a => f.putData d (f.data (f.index a))
  | .store a d => f.putData (f.index a) (f.data d)
  | .addrConst d n => f.putIndex d n
  | .addrCopy d a => f.putIndex d (f.index a)
  | .incr d a => f.putIndex d (f.index a+1)
  | .decr d a => f.putIndex d (f.index a-1)
  | .addrLoad d a => f.putIndex d (f.index (f.index a))
  | .addrStore a d => f.putIndex (f.index a) (f.index d)
  | .branchLT a b yes no => f.setPC (if f.data a < f.data b then yes else no)
  | .branchAddrLT a b yes no => f.setPC (if f.index a < f.index b then yes else no)
  | .jump target => f.setPC target
  | .halt tag => f.halt tag

def dispatch : List Instr → ℕ → Frame → Frame
  | [],_,f => f
  | i::rest,n,f => if f.pc=n then execute i f else dispatch rest (n+1) f

def step (p : List Instr) (f : Frame) : Frame :=
  if f.tag=0 then dispatch p 0 f else f

end Frame

end RestlessMatchings.NativeSolver.Binary
