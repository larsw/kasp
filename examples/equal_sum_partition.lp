% Equal sum partition: split the items into two groups with the same sum. The answer lists the
% items of the left group.
% Input: item(Id,Value).
{ left(I) } :- item(I,_).
total(T) :- T = #sum { V,I : item(I,V) }.
:- total(T), S = #sum { V,I : left(I), item(I,V) }, 2 * S != T.
#show left/1.
