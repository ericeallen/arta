namespace MutualProbe

mutual
  inductive Tree where
    | branch : (Nat → Forest) → Tree
  inductive Forest where
    | nil : Forest
    | cons : Tree → Forest → Forest
end

end MutualProbe
