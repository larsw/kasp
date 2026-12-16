% Bin packing: put every item into one of the bins so that no bin is over capacity, using as
% few bins as possible.
% Input: item(Id,Size), capacity(C) for every bin and bins(B), the number of bins on offer.
bin(1..B) :- bins(B).
1 { in(I,B) : bin(B) } 1 :- item(I,_).
:- bin(B), capacity(C), #sum { S,I : in(I,B), item(I,S) } > C.
used(B) :- in(_,B).
#minimize { 1,B : used(B) }.
#show in/2.
