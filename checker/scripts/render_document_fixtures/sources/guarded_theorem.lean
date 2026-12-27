import ArtaReader

namespace FirstBook

arta_book

#guard_msgs in
Theorem demo
  0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem usesDemo
  0 = 0
Proof
  By demo, 0 = 0, as desired
    := demo

end FirstBook
