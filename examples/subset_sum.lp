% Subset sum: every subset of the numbers that adds up to the target.
% Input: number/1 (distinct integers) and target(T).
{ pick(X) } :- number(X).
:- target(T), not T = #sum { X : pick(X) }.
#show pick/1.
